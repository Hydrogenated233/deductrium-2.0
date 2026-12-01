// Run after tsc: node --test test/test-symbol-definitions.mjs.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { NodeType } from '../js/asttype.js';
import { Assertion } from '../js/hs/core/assert.js';
import { HilbertSystem } from '../js/hs/core/core.js';
import { HSLayer } from '../js/hs/main.js';
import { initialCreativeRules } from '../js/hs/core/initial.js';

function define(system, source, contexts) {
    const cmd = system.parser().parse(source, 'cmd');
    assert.ok(cmd, source);
    return system.defineSymbol(cmd.name, cmd.nodes, contexts);
}

function run(system, source) {
    const cmd = system.parser().parse(source, 'cmd');
    assert.ok(cmd, source);
    system.fromCmd([cmd]);
}

test('definitions produce conditional witness rules and a universally quantified predicate equivalence', () => {
    const hs = new HilbertSystem();
    const layer = Object.assign(Object.create(HSLayer.prototype), {
        hilbertSystem: hs, ruleList: [], ruleListView: { refresh() {} },
    });
    layer.addRules(initialCreativeRules);
    const constant = define(hs, 'mc empty x ∀y:¬y∈x');
    const fn = define(hs, 'mf pick y,x z z=x');
    const predicate = define(hs, 'mprd isempty x x=empty');
    for (const [rule, name, expected] of [
        [constant, 'dcempty', '⊢∃x:∀y:¬y∈x→∀y:¬y∈empty'],
        [fn, 'dfpick', '⊢∀y:∀x:∃z:z=x→∀y:∀x:pick(y,x)=x'],
        [predicate, 'dvisempty', '⊢∀x:(isempty(x)↔x=empty)'],
    ]) {
        assert.equal(hs.rules.get(name), rule);
        assert.equal(rule.toString(), expected);
        assert.ok(layer.checkRuleGate(hs.parser().parse(expected, 'rule')));
    }
    run(hs, 'hyp ∃x:∀y:¬y∈x');
    run(hs, 'd <dcempty 1');
    assert.equal(hs.props.at(-1).ast.toString(), '∀y:¬y∈empty');
    run(hs, 'd a7 empty');
    assert.equal(hs.props.at(-1).ast.nodes[0].type, NodeType.ATOM_CONST);
    assert.equal(hs.parser().parse('∀empty:empty=empty', 'wff'), undefined);
    assert.throws(() => run(hs, 'var empty'));
    run(hs, 'd a7 pick(empty,empty)');
    assert.equal(hs.props.at(-1).ast.toString(), 'pick(empty,empty)=pick(empty,empty)');
    assert.throws(() => run(hs, 'hyp pick(x,x)'));
    assert.throws(() => run(hs, 'd a7 isempty(x)'));
    assert.equal(hs.parser().parse('isempty(x,y)', 'wff'), undefined);
    const substitution = hs.parser().parseCompleteWff('#sb(empty=x,x,y)');
    Assertion.reduceSbFn([], substitution);
    assert.ok(substitution.equal(hs.parser().parse('empty=y', 'wff')));
});

test('new symbol names and scope are validated without modifying the proof or rule table on failure', () => {
    const hs = new HilbertSystem();
    run(hs, 'hyp ∀taken:taken=taken');
    run(hs, 'hyp other(x)');
    const previous = hs.saveContext();
    hs.loadContext(hs.createEmptyContext());
    for (const [source, reason] of [
        ['mc taken x x=x', 'nameAlreadyExist'],
        ['mf other x z z=x', 'nameAlreadyExist'],
        ['mprd pow x x=x', 'nameAlreadyExist'],
        ['mc unused x x=y', 'free'],
        ['mf unused x,x y x=y', 'variables'],
        ['mf unused x y ∀x:y=x', 'capture'],
        ['mc unused x ∀x:x=x', 'witness'],
        ['mprd unused x unused(x)', 'recursive'],
        ['mprd unused x $0', 'free'],
    ]) {
        assert.throws(() => define(hs, source, [previous]), e => e.type === reason || e.reason === reason, source);
        assert.deepEqual([...hs.rules], []);
        assert.deepEqual(hs.definitions.serialize(), []);
        assert.deepEqual(hs.props, []);
    }
    assert.equal(hs.parser().parse('mc unused x x=x trailing', 'cmd'), undefined);
});
