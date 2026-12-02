import { NodeType } from '../../asttype.js';
import type { AST } from './ast.js';
import { initialCreativeRules } from './initial.js';
import { HSParser } from './parser.js';

export const legacyBuiltinNames: ReadonlyMap<string, string> = new Map([
    ['.setEi', '.\\esb'], ['.setEe', '.\\empnf'], ['.setCases', '.case'],
    ['.setUnordered2', '.{..}e'], ['.setPair1', '.()1'], ['.setPair2', '.()2'],
    ['.setXi', '.\\xi'], ['.setXe', '.\\xe'], ['.setNt', '.\\N\\@t'],
    ['.setAddSwap', '.+rs'], ['.setShiftBalance', '.\\Z+e\\<>'], ['.setZIntro', '.\\@\\Z'],
    ['.setZShift', '.\\Zr'], ['.setZPairAddCommute', '.\\Z+s1'], ['.Z+s', '.\\Z+s'],
]);

const builtinHeaders = new Map(initialCreativeRules.split('\n').map(raw => {
    const line = raw.trim();
    const colon = line.indexOf(':');
    return [line.slice(0, colon), line.slice(colon + 1).split(';', 1)[0]];
}));
const headerLine = /^(\s*(?:\(\d+\)\s*)?)([^\s{}:][^\s:]*)(:)([^;\r\n]*)(;[^\r\n]*)?$/;
const defaultParser = new HSParser();

function rewriteCommands(commands: string, names: ReadonlyMap<string, string>, parser: HSParser): string {
    if (!names.size || ![...names.keys()].some(name => commands.includes(name))) return commands;
    return commands.split(';').map(source => {
        let command: AST | undefined;
        try { command = parser.parse(source, 'cmd'); } catch { return source; }
        if (command?.name !== 'd' || !command.nodes[0]) return source;
        const edits: { start: number; end: number; text: string }[] = [];
        const visit = (ast: AST) => {
            if (ast.type === NodeType.ATOM_DNAME) {
                const name = names.get(ast.name);
                if (name !== undefined && ast.start !== undefined && ast.end !== undefined) {
                    edits.push({ start: ast.start, end: ast.end, text: name });
                }
            } else if (ast.type === NodeType.NODE_DNAME) ast.nodes.forEach(visit);
        };
        visit(command.nodes[0]);
        for (const { start, end, text } of edits.sort((a, b) => b.start - a.start)) {
            source = source.slice(0, start) + text + source.slice(end);
        }
        return source;
    }).join(';');
}

interface SavedSheet {
    cmds: string;
    rerecord?: { name: string; schema: string };
}
interface SavedHilbert {
    r: string;
    rbi?: [string, string][];
    rsr?: [string, string][];
    mapRules?: string[];
    s: { sheets: SavedSheet[] };
}

/** Upgrade builtin identities and only the saved references that denote them. */
export function migrateBuiltinNames<T extends SavedHilbert>(data: T, parser = defaultParser): T {
    if (typeof data.r !== 'string') return data;
    const lines = data.r.split(/\r?\n/);
    const saved = new Map<string, string>();
    for (const line of lines) {
        const entry = headerLine.exec(line.trimEnd());
        if (entry) saved.set(entry[2], entry[4].trim());
    }
    const recorded = new Map(data.rbi);
    const aliases = new Map(data.rsr);
    const occupied = new Set([...saved.keys(), ...builtinHeaders.keys(), ...recorded.values(), ...aliases.values()]);
    const refs = new Map<string, string>();
    let changed = false;
    for (const [oldName, name] of legacyBuiltinNames) {
        const actual = recorded.get(oldName) ?? aliases.get(oldName) ?? oldName;
        const savedHeader = saved.get(actual);
        if (!recorded.has(oldName) && !aliases.has(oldName) && savedHeader === undefined) continue;
        let owned = recorded.has(oldName);
        if (!owned && data.rbi === undefined && savedHeader !== undefined) {
            const current = builtinHeaders.get(name);
            try {
                owned = !!current && !!parser.parse(savedHeader, 'rule')?.equal(parser.parse(current, 'rule'));
            } catch { /* Keep unrecognized legacy rules under their old names. */ }
        }
        if (owned) {
            let next = actual;
            if (actual === oldName) {
                next = name;
                if (saved.has(name) || recorded.has(name) || aliases.has(name)) {
                    let n = 1;
                    do { next = 'qBuiltinNumber' + n++; } while (occupied.has(next));
                    occupied.add(next);
                }
                refs.set(oldName, next);
            }
            if (!recorded.has(name) && recorded.has(oldName)) recorded.set(name, next);
            if (next !== name && !aliases.has(name)) aliases.set(name, next);
        }
        if (recorded.delete(oldName) || aliases.has(oldName) || refs.has(oldName)) changed = true;
        aliases.delete(oldName);
    }
    if (!changed) return data;
    const rewriteName = (name: string) => refs.get(name) ?? name;
    return {
        ...data,
        r: lines.map(line => line.replace(headerLine, (_all, before: string, id: string, colon: string, header: string, proof?: string) =>
            before + rewriteName(id) + colon + header + (proof ? rewriteCommands(proof, refs, parser) : ''))).join('\n'),
        ...(data.rbi === undefined ? {} : { rbi: [...recorded] }),
        rsr: [...aliases],
        ...(data.mapRules === undefined ? {} : { mapRules: data.mapRules.map(rewriteName) }),
        s: { ...data.s, sheets: data.s.sheets.map(sheet => ({
            ...sheet, cmds: rewriteCommands(sheet.cmds || '', refs, parser),
            ...(sheet.rerecord ? { rerecord: { ...sheet.rerecord, name: rewriteName(sheet.rerecord.name) } } : {}),
        })) },
    };
}
