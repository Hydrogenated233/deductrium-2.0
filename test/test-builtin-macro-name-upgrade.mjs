import assert from 'node:assert/strict';
import { test } from 'node:test';
import { NodeType } from '../js/asttype.js';
import { HSLayer } from '../js/hs/main.js';
import { Serde } from '../js/hs/serde.js';
import { HilbertSystem } from '../js/hs/core/core.js';
import { HSParser } from '../js/hs/core/parser.js';
import { initialCreativeRules } from '../js/hs/core/initial.js';

const names = new Map([
    ['.setEi', String.raw`.\esb`], ['.setEe', String.raw`.\empnf`], ['.setCases', '.case'],
    ['.setUnordered2', '.{..}e'], ['.setPair1', '.()1'], ['.setPair2', '.()2'],
    ['.setXi', String.raw`.\xi`], ['.setXe', String.raw`.\xe`], ['.setNt', String.raw`.\N\@t`],
    ['.setAddSwap', '.+rs'], ['.setShiftBalance', String.raw`.\Z+e\<>`], ['.setZIntro', String.raw`.\@\Z`],
    ['.setZShift', String.raw`.\Zr`], ['.setZPairAddCommute', String.raw`.\Z+s1`], ['.Z+s', String.raw`.\Z+s`],
]);
const parser = new HSParser();
const byNewName = new Map([...names].map(([old, name]) => [name, old]));
const escaped = [...byNewName.keys()].map(n => n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
const oldLibrary = initialCreativeRules.replace(new RegExp(`(?:${escaped.join('|')})(?!\\w)`, 'g'), n => byNewName.get(n));
const leaves = tree => tree.flatMap(n => n.children ? leaves(n.children) : [n]);
function layerWith(text) {
    const layer = Object.create(HSLayer.prototype);
    const hs = layer.hilbertSystem = new HilbertSystem();
    layer.ruleList = [];
    layer.navigator = { close() {} };
    const list = () => ({ idCounter: 1, expandedFolders: new Set(), setData() {}, refresh() {} });
    layer.ruleListView = list();
    layer.propListView = list();
    layer.sheetGui = { sheets: [], activeIndex: 0, restoreExpanded() {}, render() {}, saveCurrentSheet() {
        this.sheets[this.activeIndex].ctx = hs.saveContext();
    } };
    layer.serde = new Serde(layer, hs, layer.ruleList, layer.propListView, layer.ruleListView);
    if (text) layer.addRules(text);
    return layer;
}
function saveWith(r, commands, extras = {}) {
    return { r, ri: 300, rsr: [], ...extras,
        s: { activeIndex: 1, sheets: commands.map((cmds, i) => ({ name: `sheet ${i}`, cmds })) } };
}
const errors = hs => [...hs.rules].filter(([, rule]) => rule.error).map(([name]) => name);

test('all requested names are atomic rules and their proofs still verify', () => {
    const hs = layerWith(initialCreativeRules).hilbertSystem;
    assert.deepEqual(errors(hs), []);
    for (const [old, name] of names) {
        const ast = parser.parse(name, 'dname');
        assert.equal(ast.type, NodeType.ATOM_DNAME, name);
        assert.equal(ast.name, name);
        assert.equal(ast.end, name.length);
        assert.ok(hs.rules.get(name)?.step?.length, name);
        assert.equal(hs.rules.has(old), false);
    }
    for (const name of ['.()1', '.()2']) {
        const call = parser.parse(`d mp(#,${name}) 1`, 'cmd').nodes[0];
        assert.equal(call.nodes[2].type, NodeType.ATOM_DNAME);
        assert.equal(call.nodes[2].name, name);
        assert.equal(call.toString(), `mp(#,${name})`);
        const lifted = parser.parse(`v${name}`, 'dname');
        assert.equal(lifted.toString(), `v${name}`);
        assert.equal(lifted.nodes[0].name, name);
        assert.equal(lifted.end, name.length + 1);
    }
    assert.ok(hs.rules.has('.<=Rel') && hs.rules.has('.<=Order'));
});

test('old builtin rules, nested proof references, and multiple sheets migrate together', () => {
    assert.notEqual(oldLibrary, initialCreativeRules);
    const user = 'qProjection:⊢(x,y)=(x,y)→x=x;.setPair1 x y x y;';
    const data = saveWith(oldLibrary + '\n' + user,
        ['d .setPair1 x y x y;d a7 (x,y);d mp(.setPair1,#) 2', 'd .setPair2 x y x y;d qProjection']);
    const layer = layerWith();
    layer.serde.deserialize(data);
    const hs = layer.hilbertSystem;
    assert.deepEqual(errors(hs), []);
    assert.ok(hs.rules.get('qProjection').step.length);
    assert.deepEqual(hs.genCmd(layer.sheetGui.sheets[0].ctx.props), ['.()1 x y x y', 'a7 (x,y)', 'mp(.()1,#) 2']);
    assert.deepEqual(hs.genCmd(), ['.()2 x y x y', 'qProjection']);
    assert.ok(leaves(layer.ruleList).some(node => node.name === '.()1'));
    assert.ok(!leaves(layer.ruleList).some(node => node.name === '.setPair1'));
    const upgraded = layer.serde.serialize();
    layer.serde.deserialize(upgraded);
    assert.deepEqual(layer.serde.serialize(), upgraded);
});

test('builtin identity keys migrate without taking user rule names', () => {
    const old = layerWith(oldLibrary), h = old.hilbertSystem;
    const rbi = [...h.rules.keys()].map(name => [name, name === '.Z+s' ? 'qSum' : name]);
    h.renameD('.Z+s', 'qSum');
    leaves(old.ruleList).find(node => node.name === '.Z+s').name = 'qSum';
    const added = 'qDependent:⊢$x∈ℤ→$y∈ℤ→$x+$y=$y+$x;qSum $x $y;\n.()1:⊢P→P;.i P;';
    old.addRules(added);
    const r = old.serde.serializeRulelist();
    const data = saveWith(r, ['d .setPair1 x y x y', 'd qDependent x y;d .()1'], {
        rsr: [['.Z+s', 'qSum']],
        rbi,
    });
    const layer = layerWith();
    // Pass the modern library only on editions which refresh creative defaults.
    if (layer.serde.captureBuiltins) layer.serde.deserialize(data, initialCreativeRules);
    else layer.serde.deserialize(data);
    const hs = layer.hilbertSystem;
    assert.deepEqual(errors(hs), []);
    assert.equal(hs.getSysRuleName(String.raw`.\Z+s`), 'qSum');
    assert.equal(hs.rules.get('.()1').toString(), '⊢P→P');
    const migrated = hs.getSysRuleName('.()1');
    assert.notEqual(migrated, '.()1');
    assert.equal(hs.genCmd(layer.sheetGui.sheets[0].ctx.props)[0], `${migrated} x y x y`);
    assert.equal(hs.props.length, 2);
});
