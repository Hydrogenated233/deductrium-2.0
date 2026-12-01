// Run after tsc: node --test test/test-symbol-definitions.mjs.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { NodeType } from '../js/asttype.js';
import { Assertion } from '../js/hs/core/assert.js';
import { HilbertSystem } from '../js/hs/core/core.js';
import { HSLayer } from '../js/hs/main.js';
import { checkDeletion, deleteSelection, planDeletion } from '../js/hs/editing.js';
import { findTargets } from '../js/hs/targets.js';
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

test('deletion unregisters constants, functions and predicates so their names can be defined again', () => {
    const hs = new HilbertSystem();
    const definitions = [
        ['mc empty x x=x', 'dcempty', 'empty'],
        ['mf pick x,y z z=x', 'dfpick', 'pick'],
        ['mprd isempty x x=x', 'dvisempty', 'isempty'],
    ];
    for (const [source, name, symbol] of definitions) {
        define(hs, source);
        assert.deepEqual(findTargets(hs, [], name, 'del'), [{ kind: 'macro', name }]);
        for (const operation of ['inln', 'entr', 'rename']) assert.deepEqual(findTargets(hs, [], name, operation), []);
        const plan = planDeletion(hs, [], [name]);
        checkDeletion(hs, plan, []);
        assert.ok(hs.definitions.get(symbol));
        deleteSelection(hs, plan, []);
        assert.equal(hs.rules.has(name), false);
        assert.equal(hs.definitions.get(symbol), undefined);
        assert.equal(hs.parser().parse(symbol, 'item').type, NodeType.ATOM_ITEM);
        assert.ok(define(hs, source));
    }
});

test('a definition cannot be deleted while a surviving rule or inactive sheet uses it', () => {
    const hs = new HilbertSystem();
    define(hs, 'mc empty x x=x');
    define(hs, 'mf pick x z z=x');
    define(hs, 'mprd isempty x pick(x)=empty');
    run(hs, 'd dvisempty');
    run(hs, 'hyp pick(empty)=empty');
    const sheet = hs.saveContext();
    hs.loadContext(hs.createEmptyContext());
    const before = hs.definitions.serialize();
    for (const [name, owner] of [['dcempty', 'dvisempty'], ['dfpick', 'dvisempty']]) {
        const plan = planDeletion(hs, sheet.props, [name]);
        assert.throws(() => deleteSelection(hs, plan, [sheet]), e => e.type === 'delFail' && e.rely[0]?.name === owner);
    }
    const all = ['dcempty', 'dfpick', 'dvisempty'];
    assert.throws(() => deleteSelection(hs, planDeletion(hs, [], all), [sheet]), e => e.type === 'delFail' && e.rely[0] === sheet.props[0]);
    assert.throws(() => deleteSelection(hs, planDeletion(hs, [sheet.props[0]], all), [sheet]), e => e.type === 'delFail' && e.rely[0] === sheet.props[1]);
    assert.deepEqual(hs.definitions.serialize(), before);
    assert.deepEqual([...hs.rules.keys()], all);
    assert.equal(sheet.props.length, 2);
    deleteSelection(hs, planDeletion(hs, sheet.props, all), [sheet]);
    assert.equal(sheet.props.length, 0);
    assert.equal(hs.rules.size, 0);
    assert.deepEqual(hs.definitions.serialize(), []);
});

test('a substitution argument can keep a definition in use even after it simplifies away', () => {
    const hs = new HilbertSystem();
    const layer = Object.assign(Object.create(HSLayer.prototype), {
        hilbertSystem: hs, ruleList: [], ruleListView: { refresh() {} },
    });
    layer.addRules(initialCreativeRules);
    define(hs, 'mf pick x z z=x');
    run(hs, 'd a7 #sb(x,y,pick(x))');
    assert.equal(hs.props[0].ast.toString(), 'x=x');
    assert.throws(() => checkDeletion(hs, planDeletion(hs, [], ['dfpick']), []), e =>
        e.type === 'delFail' && e.item.name === 'dfpick' && e.rely[0] === hs.props[0]);
    deleteSelection(hs, planDeletion(hs, hs.props, ['dfpick']), []);
    assert.equal(hs.rules.has('dfpick'), false);
    assert.equal(hs.props.length, 0);
});
