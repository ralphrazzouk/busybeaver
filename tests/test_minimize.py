"""Partition-refinement invariants, not claims of globally minimal Turing machines."""

import pytest

from bb.minimize import minimize_nql, minimize_table, write_nql
from bb.nqltm import NqlMachine


def test_partition_refines_through_successors_until_stable():
    rows = [
        ((1, 1, 1), (0, -1, 2)),
        ((0, -1, 3), (1, 1, 3)),
        ((0, -1, 4), (1, 1, 4)),
        (None, None),
        (None, None),
    ]
    blocks, count = minimize_table(rows, 2)
    assert blocks == [0, 1, 1, 2, 2]
    assert count == 3


def test_partition_distinguishes_write_move_halt_and_later_successors():
    rows = [
        ((0, 1, 0),),
        ((1, 1, 1),),
        ((0, -1, 2),),
        (None,),
        ((0, 1, 3),),
        ((0, 1, 4),),
    ]
    assert minimize_table(rows, 1) == (list(range(6)), 6)
    assert minimize_table([(None, None, None), (None, None, None)], 3) == ([0, 0], 1)


def test_minimize_merges_equivalent_states_preserves_entry_and_is_idempotent(tmp_path):
    machine = NqlMachine(
        ["entry", "left", "right", "halt_left", "halt_right"],
        [
            (1, 1, 1, 0, -1, 2),
            (0, -1, 3, 1, 1, 3),
            (0, -1, 4, 1, 1, 4),
            (0, 1, -1, 0, 1, -1),
            (0, 1, -1, 0, 1, -1),
        ],
    )
    minimized = minimize_nql(machine)
    assert minimized.names == ["entry", "left", "halt_left"]
    assert minimized.table == [(1, 1, 1, 0, -1, 1), (0, -1, 2, 1, 1, 2), (0, 1, -1, 0, 1, -1)]
    assert minimize_nql(minimized) == minimized
    for budget in range(8):
        expected = machine.run(budget)[:4]
        assert minimized.run(budget)[:4] == expected
        assert minimized.run_fast(budget, chunk=2) == expected
    path = tmp_path / "minimized.tm"
    write_nql(minimized, str(path))
    assert NqlMachine.load(str(path)) == minimized


def test_minimize_preserves_a_nonhalting_machine():
    machine = NqlMachine(["entry", "copy"], [(1, -1, 1, 0, 1, 0), (1, -1, 0, 0, 1, 1)])
    minimized = minimize_nql(machine)
    assert minimized.states == 1
    assert minimized.names[0] == "entry"
    assert minimize_nql(minimized) == minimized
    for budget in (0, 1, 2, 5, 17, 50):
        assert minimized.run(budget)[:4] == machine.run(budget)[:4]


@pytest.mark.parametrize("write,move", [(1, -1), (0, 1), (1, 1)], ids=["halt-write", "halt-move", "halt-write-and-move"])
def test_minimize_preserves_explicit_nql_halt_effects(write, move):
    # Both terminal states are graph-reachable; only the last is visited from blank tape.
    machine = NqlMachine(
        ["entry", "erase_left", "other_halt"],
        [(0, 1, 2, 0, 1, 1), (0, -1, -1, 0, -1, -1), (write, move, -1, write, move, -1)],
    )
    minimized = minimize_nql(machine)
    expected = (True, 2, {1: 1} if write else {}, 1 + move)
    assert machine.run(2)[:4] == expected
    assert minimized.run(2)[:4] == expected
    assert minimized.run_fast(2, chunk=1) == expected
    assert minimize_nql(minimized) == minimized
