import assert from 'node:assert/strict';
import { test } from 'node:test';
import { initMap, blockMap, nameMap } from '../js/hy/maploader.js';
import { Polygon } from '../js/hy/tiling.js';
import { HSParser } from '../js/hs/core/parser.js';
import { getSurvivalRules } from '../js/hs/rewards.js';

const polygon = new Polygon(6, 4);
const log = console.log;
try { console.log = () => {}; initMap(polygon); }
finally { console.log = log; }
function at(name, ...edges) {
    const path = nameMap.get(name).split(',').map(Number);
    for (const edge of edges) polygon.getNeighborAndDir(path, edge, false);
    return blockMap.get(path.join(','));
}

// The extension starts at a named anchor so existing map order stays intact.
const tiles = [...blockMap.values()];
const start = tiles.indexOf(at('infprm', 2));
const extension = tiles.slice(start, start + 80);

test('number areas keep their four entrances, payouts and complete gate formulas', () => {
    assert.equal(extension.length, 80);
    assert.match(at('infprm', 2).text, /Prime\(y\)∧Prime\(z\)/);
    assert.equal(at('Z299', 3, 1).name, 'dQ');
    assert.equal(at('natop', 5, 2, 2).name, 'dQn');
    assert.equal(at('dZn', 0).text, '0.375 = Q((+3,+8))');
    assert.equal(at('dCauchy2R', 0).name, 'Cauchy2R@R');
    const values = key => extension.flatMap(tile => tile.data?.[key] ?? []);
    assert.deepEqual(values('getD'), [9.99e11, 142857, 1.414e6, 1e7]);
    assert.deepEqual(values('payD'), [1e5, 2e5, 1e6]);
    assert.equal(values('p').length, 24);
    assert.equal(values('d').length, 16);
    for (const { data, text } of extension) {
        if (!data?.p && !data?.d) continue;
        const kind = data.p ? 'wff' : 'rule';
        const parser = new HSParser();
        const ast = parser.parse(text.replaceAll('\n', ''), kind);
        assert.ok(ast, text);
        assert.equal(parser.token, undefined, text);
        assert.ok(ast.equal(parser.parse(ast.toString(), kind)), text);
    }
});

test('each number reward grants its own definitions, including the two conversions', () => {
    const expected = {
        dQ: ['dfQ', 'dQ'], dQn: ['dQ-2', 'dQ-1', 'dQ0', 'dQ1', 'dQ2'],
        dQop1: ['dZ-', 'dQ+', 'dQ-'], 'dQ<=': ['dQ<='], 'dQ*': ['dQ*'], 'dQ/': ['dQ/'],
        dR: ['ddkCut', 'dR'], dRn: ['dR-2', 'dR-1', 'dR0', 'dR1', 'dR2'],
        dQ2R: ['dQ2R'], 'dR+': ['dR+'], 'dR-': ['dR-'], 'dR<=': ['dR<='],
        'dR*': ['dR*1', 'dR*2'], 'dR/': ['dR/1', 'dR/2'], dsqrt: ['dsqrt'],
        dQsqrt2: ['dQsqrt2'], dCauchy: ['dCauchy'], dCauchy2R: ['dCauchy2R'],
    };
    const unlocks = extension.filter(tile => tile.data?.unl);
    assert.equal(unlocks.length, Object.keys(expected).length);
    for (const [name, rules] of Object.entries(expected)) {
        assert.ok(unlocks.includes(at(name)), name);
        assert.equal(at(name).type, 3, name);
        const text = getSurvivalRules(new Set([name]), new Map());
        const granted = text.split('\n').filter(Boolean).map(line => line.split(':')[0]);
        assert.deepEqual(granted, ['mp', 'a1', 'a2', ...rules], name);
    }
});
