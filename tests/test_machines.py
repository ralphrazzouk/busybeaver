"""Fast simulator checks; bb.tm stops before HALT writes/moves, NQL executes them."""

from __future__ import annotations

from itertools import permutations, product

import pytest

from bb import tm
from bb.nqltm import NqlMachine

# Standard champion scores include the halt write; bb.tm deliberately does not.
CHAMPIONS = [
    pytest.param("1RZ1RZ", 1, 0, 1, id="bb1"),
    pytest.param("1RB1LB_1LA1RZ", 6, 4, 4, id="bb2"),
    pytest.param("1RB1RZ_1LB0RC_1LC1LA", 21, 5, 5, id="bb3"),
    pytest.param("1RB1LB_1LA0LC_1RZ1LD_1RD0RA", 107, 12, 13, id="bb4"),
]


def _load_standard_as_nql(spec, tmp_path):
    machine = tm.Machine.parse(spec)
    names = list("ABCDEFGHIJKLMNOPQRSTUVWXY"[:machine.states])
    lines = []
    for q, name in enumerate(names):
        row = []
        for symbol in range(2):
            transition = machine.get(q, symbol)
            if transition is None:
                row.extend((str(symbol), "R", "HALT"))
            else:
                target = "HALT" if transition.to == tm.HALT else names[transition.to]
                row.extend((str(transition.write), "R" if transition.move == 1 else "L", target))
        lines.append(f"{name} = {' '.join(row)}")
    path = tmp_path / "machine.tm"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return NqlMachine.load(str(path))


@pytest.mark.parametrize("spec,steps,pre_halt_ones,standard_ones", CHAMPIONS)
def test_busy_beaver_champions_and_exact_halting_conventions(spec, steps, pre_halt_ones, standard_ones, tmp_path):
    machine = tm.Machine.parse(spec)
    nql = _load_standard_as_nql(spec, tmp_path)
    assert nql.states == machine.states
    before = tm.run(machine, steps - 1)
    assert not before.halted
    assert nql.run(steps - 1) == (False, steps - 1, before.final.tape, before.final.head, before.final.state)
    assert nql.run_fast(steps - 1, chunk=3) == (False, steps - 1, before.final.tape, before.final.head)

    transition = machine.get(before.final.state, before.final.read())
    assert transition is not None
    assert transition.to == tm.HALT
    expected_tape = before.final.tape.copy()
    if transition.write:
        expected_tape[before.final.head] = transition.write
    else:
        expected_tape.pop(before.final.head, None)
    expected_head = before.final.head + transition.move
    assert len(expected_tape) == standard_ones

    for budget in (steps, steps + 1, steps + 10):
        result = tm.run(machine, budget)
        assert (result.halted, result.steps, result.ones) == (True, steps, pre_halt_ones)
        assert result.final.tape == before.final.tape
        assert result.final.head == before.final.head
        assert result.final.state == before.final.state
        assert nql.run(budget) == (True, steps, expected_tape, expected_head, -1)
        assert nql.run_fast(budget, chunk=3) == (True, steps, expected_tape, expected_head)


@pytest.mark.parametrize("spec", ["---1RA", "1RZ1RA", "0LZ1RA"])
def test_tm_halt_does_not_write_move_or_change_state(spec):
    machine = tm.Machine.parse(spec)
    config = tm.Config(state=0, head=4, tape={-2: 1}, steps=9)
    expected = tm.Config(state=0, head=4, tape={-2: 1}, steps=9)
    assert tm.is_halting_transition(machine, config)
    assert not tm.step(machine, config)
    assert config == expected
    assert tm.run(machine, 0, config) == tm.RunResult(False, 9, 1, expected)
    result = tm.run(machine, 1, config)
    assert result.final is config
    assert result == tm.RunResult(True, 10, 1, tm.Config(0, 4, {-2: 1}, 10))


def test_tm_budgets_are_additional_and_zero_is_a_noop():
    machine = tm.Machine.parse("1RB1LB_1LA0LC_1RZ1LD_1RD0RA")
    config = tm.initial()
    assert tm.run(machine, 0, config) == tm.RunResult(False, 0, 0, tm.initial())
    for budget in (1, 7, 20, 78):
        previous_steps = config.steps
        result = tm.run(machine, budget, config)
        assert result.final is config
        assert result.steps == previous_steps + budget
        assert not result.halted
        assert result == tm.run(machine, result.steps)
    result = tm.run(machine, 1, config)
    assert result == tm.run(machine, 107)


@pytest.mark.parametrize("spec", ["---1RA", "0RB1LB_1RA---", "0RA1LA2RZ"])
def test_parse_roundtrip(spec):
    machine = tm.Machine.parse(f"  {spec}\n")
    assert str(machine) == spec
    assert tm.Machine.parse(str(machine)) == machine
    assert len(machine.table) == machine.states * machine.symbols


def test_out_of_range_state_letter_is_normalized_to_halt():
    assert tm.Machine.parse("1RY0LB") == tm.Machine.parse("1RZ0LZ")
    assert str(tm.Machine.parse("1RY0LB")) == "1RZ0LZ"


@pytest.mark.parametrize("spec", ["", "_", "1R", "1RA_", "1RA_0RA1RA", "2RA0RA", "xRA0RA", "1XA0RA", "1Ra0RA", "1R?0RA", "_".join(["0RA---"] * 26)])
def test_parse_rejects_malformed_specs(spec):
    with pytest.raises(ValueError):
        tm.Machine.parse(spec)


def test_canonical_is_invariant_under_nonstart_permutations():
    machine = tm.Machine.parse("1RB1LB_1LA0LC_1RZ1LD_1RD0RA")
    for rest in permutations(range(1, machine.states)):
        order = (0, *rest)
        renaming = {old: new for new, old in enumerate(order)}
        table = tuple(
            None if transition is None else tm.Transition(
                transition.write, transition.move,
                tm.HALT if transition.to == tm.HALT else renaming[transition.to],
            )
            for old in order
            for transition in machine.table[2 * old:2 * old + 2]
        )
        permuted = tm.Machine(machine.states, machine.symbols, table)
        assert machine.isomorphic(permuted)
        assert machine.canonical() == permuted.canonical()
        assert tm.run(permuted, 107).final.tape == tm.run(machine, 107).final.tape
    assert machine.canonical().canonical() == machine.canonical()
    assert not machine.isomorphic(tm.Machine.parse("0RB1LB_1LA0LC_1RZ1LD_1RD0RA"))


def test_canonical_drops_only_graph_unreachable_states():
    machine = tm.Machine.parse("1RC---_0RB1RB_0RA1RC")
    assert machine.reachable_states() == {0, 2}
    assert str(machine.canonical()) == "1RB---_0RA1RB"
    assert machine.canonical().canonical() == machine.canonical()


def test_nql_loader_preserves_entry_order_and_forward_references(tmp_path):
    path = tmp_path / "named.tm"
    path.write_text("\nentry.(#2) = 1 L later 0 R HALT\n\nlater = 0 R entry.(#2) 1 L HALT\n", encoding="utf-8")
    machine = NqlMachine.load(str(path))
    assert machine.names == ["entry.(#2)", "later"]
    assert machine.table == [(1, -1, 1, 0, 1, -1), (0, 1, 0, 1, -1, -1)]


@pytest.mark.parametrize("text,error", [
    ("A = 0 R A 1 L A\nA = 0 R A 1 L A\n", ValueError),
    ("A = 0 R HALT\n", ValueError),
    ("A = 0 R missing 1 L HALT\n", KeyError),
])
def test_nql_loader_rejects_duplicate_incomplete_or_missing_states(tmp_path, text, error):
    path = tmp_path / "invalid.tm"
    path.write_text(text, encoding="utf-8")
    with pytest.raises(error):
        NqlMachine.load(str(path))


@pytest.mark.parametrize("direction", [-1, 1], ids=["grow-left", "grow-right"])
@pytest.mark.parametrize("chunk", [1, 2, 3, 7])
def test_bytearray_growth_preserves_absolute_cells_and_head(direction, chunk):
    machine = NqlMachine(["paint"], [(1, direction, 0, 1, direction, 0)])
    for budget in (0, 1, chunk, chunk + 1, 4 * chunk, 9 * chunk + 1):
        expected = (False, budget, {direction * i: 1 for i in range(budget)}, direction * budget)
        assert machine.run(budget) == (*expected, 0)
        assert machine.run_fast(budget, chunk=chunk) == expected


@pytest.mark.parametrize("chunk", [1, 2, 3, 7, 32])
def test_sparse_and_bytearray_agree_during_reversals_erasure_and_halt(chunk, tmp_path):
    machine = _load_standard_as_nql("1RB1LB_1LA0LC_1RZ1LD_1RD0RA", tmp_path)
    for budget in (0, 1, 2, 3, 6, 7, 8, 31, 32, 33, 105, 106, 107, 108):
        assert machine.run_fast(budget, chunk=chunk) == machine.run(budget)[:4]


def test_all_one_state_binary_tables_agree_exactly():
    transitions = list(product((0, 1), (-1, 1), (-1, 0)))
    for zero, one in product(transitions, repeat=2):
        machine = NqlMachine(["A"], [(*zero, *one)])
        for budget in (0, 1, 2, 7, 17):
            assert machine.run_fast(budget, chunk=2) == machine.run(budget)[:4], (zero, one, budget)
