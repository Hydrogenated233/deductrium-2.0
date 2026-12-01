import { NodeType } from "../../asttype.js";
import { Assertion, AtomSolver } from "./assert.js";
import { AST } from "./ast.js";
import type { HSContext } from "./core.js";
import { Deduction, Proposition } from "./deduction.js";
import { HSError } from "./error.js";
import { initialCreativeRules, initialSurvivalRules } from "./initial.js";

export const definitionCommands = ["mc", "mf", "mprd"] as const;
export type DefinitionCommand = typeof definitionCommands[number];
export const isDefinitionCommand = (value: unknown): value is DefinitionCommand =>
    definitionCommands.some(command => command === value);
const definitionRuleName = (command: DefinitionCommand, name: string) =>
    (command === "mc" ? "dc" : command === "mf" ? "df" : "dv") + name;
const identifier = /^[a-z][a-z0-9_]*$/;
const builtinLines = [initialCreativeRules, initialSurvivalRules].join("\n").split("\n").map(line => line.trim())
    .filter(line => !line.startsWith("{") && !line.startsWith("}") && !line.startsWith("//") && line.includes(":"));
const builtinRules = new Set(builtinLines.map(line => line.slice(0, line.indexOf(":"))));
// Also reserve symbols in builtins which the player has not unlocked yet.
const builtinText = builtinLines.join("\n");
function reserved(command: DefinitionCommand, name: string) {
    return builtinRules.has(definitionRuleName(command, name)) || (command === "mc"
        ? new RegExp("(?<![A-Za-z0-9_$#])" + name + "(?![A-Za-z0-9_])").test(builtinText)
        : new RegExp("(?<![A-Za-z0-9_$#])" + name + "\\(").test(builtinText));
}

type SymbolDefinition = { command: DefinitionCommand; arity: number };

export class SymbolDefinitions {
    private readonly symbols = new Map<string, SymbolDefinition>();
    get(name: string) { return this.symbols.get(name); }
    isConstant(name: string) { return this.get(name)?.command === "mc"; }
    symbolForRule(name: string): string | undefined {
        const symbol = name.slice(2);
        const command = this.get(symbol)?.command;
        if (command !== undefined && definitionRuleName(command, symbol) === name) return symbol;
    }
    isDefinitionRule(name: string) { return this.symbolForRule(name) !== undefined; }
    removeRule(name: string) {
        const symbol = this.symbolForRule(name);
        if (symbol !== undefined) this.symbols.delete(symbol);
    }
    serialize() { return [...this.symbols].map(([name, { command, arity }]) => [name, command, arity] as const); }
    restore(data: unknown) {
        this.symbols.clear();
        if (!Array.isArray(data)) return;
        for (const entry of data) {
            if (!Array.isArray(entry)) continue;
            const [name, command, arity] = entry;
            if (typeof name === "string" && identifier.test(name) && isDefinitionCommand(command) && !reserved(command, name) &&
                Number.isSafeInteger(arity) && (command === "mc" ? arity === 0 : arity > 0)) {
                this.symbols.set(name, { command, arity });
            }
        }
    }

    add(command: DefinitionCommand, args: AST[], rules: Map<string, Deduction>, contexts: readonly HSContext[]): Deduction {
        if (args.length !== (command === "mf" ? 4 : 3)) throw HSError.definition("arguments");
        const name = args[0].name;
        if (!identifier.test(name)) throw HSError.definition("name");
        const ruleName = definitionRuleName(command, name);
        if (this.symbols.has(name) || rules.has(ruleName) || reserved(command, name)) throw HSError.nameAlreadyExist(name);
        const mentions = (ast: AST): boolean => (ast.name === name && (command === "mc"
            ? ast.isAtom() !== undefined || ast.type === NodeType.ATOM_CONST || ast.type === NodeType.FN || ast.type === NodeType.PRED
            : ast.type === NodeType.FN || ast.type === NodeType.PRED)) || ast.nodes.some(mentions);
        const inProps = (props: Proposition[]): boolean => props.some(p =>
            mentions(p.ast) || (p.from.type === "d" && Object.values(p.from.data.replaceValues).some(mentions)) ||
            (p.children !== undefined && inProps(p.children)));
        // Adding a definition must not change how any existing proof is read, including inactive sheets.
        for (const rule of rules.values()) {
            if (mentions(rule.conclusion) || rule.conditions.some(mentions) || (rule.step && inProps(rule.step)) ||
                (command === "mc" && rule.assertions.some(a => [...(AtomSolver.print(a) ?? "").matchAll(/[a-z][a-z0-9_]*/g)].some(m => m[0] === name)))) {
                throw HSError.nameAlreadyExist(name);
            }
        }
        if (contexts.some(ctx => inProps(ctx.props))) throw HSError.nameAlreadyExist(name);

        const params = command === "mc" ? [] : args[1].name.split(",").map(param => param.trim());
        const witness = command === "mc" ? args[1].name : command === "mf" ? args[2].name : undefined;
        const variables = [...params, ...(witness === undefined ? [] : [witness])];
        if (variables.some(value => !identifier.test(value) || this.isConstant(value) || value === name) ||
            new Set(variables).size !== variables.length) throw HSError.definition("variables");
        const original = args[args.length - 1].clone();
        original.checkWFF();
        if (original.getReplvarsNameArrayByOrder().length || original.getLocalvars().size) throw HSError.definition("free");
        if (mentions(original)) throw HSError.definition("recursive");
        Assertion.reduceSbFn([], original);
        if (original.hasSbFn()) throw HSError.definition("free");

        const variable = (value: string) => new AST(NodeType.ATOM_ITEM, value);
        const quantify = (quantifier: string, value: string, formula: AST) =>
            new AST(NodeType.QUANT, quantifier, variable(value), formula);
        const all = (formula: AST) => params.reduceRight((body, param) => quantify("\\a", param, body), formula);
        let usedWitness = false;
        const visit = (ast: AST, bound: ReadonlySet<string>): AST => {
            if (ast.type === NodeType.ATOM_ITEM && /^[a-z]/.test(ast.name) && !bound.has(ast.name)) {
                if (!variables.includes(ast.name)) throw HSError.definition("free");
                if (ast.name === witness) {
                    usedWitness = true;
                    if (params.some(param => bound.has(param))) throw HSError.definition("capture");
                    return new AST(command === "mc" ? NodeType.ATOM_CONST : NodeType.FN, name, ...params.map(variable));
                }
            }
            const binder = ast.getBoundVarName();
            if (binder === undefined) return new AST(ast.type, ast.name, ...ast.nodes.map(child => visit(child, bound)));
            const nested = new Set([...bound, binder]);
            const scoped = ast.type === NodeType.RPL ? 0 : ast.nodes.length - 1;
            const declaration = ast.type === NodeType.RPL ? 1 : 0;
            return new AST(ast.type, ast.name, ...ast.nodes.map((child, index) => index === declaration ? child.clone()
                : visit(child, index === scoped ? nested : bound)));
        };
        const body = visit(original, new Set());
        if (witness !== undefined && !usedWitness) throw HSError.definition("witness");
        const conclusion = witness === undefined
            ? all(new AST(NodeType.LOGIC, "<>", new AST(NodeType.PRED, name, ...params.map(variable)), body))
            : new AST(NodeType.LOGIC, ">", all(quantify("\\e", witness, original)), all(body));
        const rule = new Deduction(new Set(), new AST(NodeType.ATOM_DNAME, ruleName), [], [], conclusion);
        this.symbols.set(name, { command, arity: params.length });
        rules.set(ruleName, rule);
        return rule;
    }
}
