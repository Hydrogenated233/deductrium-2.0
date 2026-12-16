import assert from 'node:assert/strict';
import { test } from 'node:test';
import { HSLayer } from '../js/hs/main.js';
import { HilbertSystem } from '../js/hs/core/core.js';
import { initialCreativeRules } from '../js/hs/core/initial.js';
import { Serde } from '../js/hs/serde.js';

function createLayer() {
    const layer = Object.create(HSLayer.prototype);
    const hs = layer.hilbertSystem = new HilbertSystem();
    layer.ruleList = [];
    layer.ruleListView = { refresh() {} };
    layer.refresh = () => {};
    const gui = { sheets: [], render() {}, restoreExpanded() {} };
    layer.getSheetGui = () => gui;
    const serde = new Serde(layer, hs, layer.ruleList, { setData() {} }, layer.ruleListView);
    return { layer, hs, serde };
}

test('integer proofs survive reload when user macros precede the integer toolkit', () => {
    const { layer, serde } = createLayer();
    layer.addRules(initialCreativeRules);
    layer.addRules('negative:⊢-1∈ℤ;.-1@Z\nsum:⊢+2+-3=-1;.+2+-3\nouter:⊢-1∈ℤ;negative');
    const macros = layer.ruleList.splice(-3);
    layer.ruleList.unshift(...macros.reverse());
    const saved = serde.serializeRulelist();
    assert.ok(!saved.includes(').-1@Z:'), 'generated proofs are not saved in the rule tree');
    const restored = createLayer();
    restored.serde.deserialize({ r: saved, s: { sheets: [{ name: 'Proof', cmds: 'outer;sum' }], activeIndex: 0 } });
    for (const name of ['negative', 'sum', 'outer', '.-1@Z', '.+2+-3']) {
        const rule = restored.hs.rules.get(name);
        assert.equal(rule?.error, undefined, name);
        assert.ok(rule?.step?.length, name);
    }
    assert.deepEqual(restored.layer.ruleList.slice(0, 3).map(r => r.name), ['outer', 'sum', 'negative']);
    assert.deepEqual(restored.hs.props.map(p => p.ast.toString()), ['-1∈ℤ', '+2+-3=-1']);
});

test('missing or cyclic integer bridges cannot validate generated proofs', () => {
    for (const bridge of ['', '.@Z:⊢-1∈ℤ;negative']) {
        const { layer, hs } = createLayer();
        layer.addRules('negative:⊢-1∈ℤ;.-1@Z\ndZ:ax:.\n' + bridge);
        assert.ok(hs.rules.get('negative').error);
        assert.equal(hs.rules.has('.-1@Z'), false);
    }
});
