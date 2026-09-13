"""Regression tests for an experimental binary-tape kernel, not a complete Markov search machine."""
import importlib.util
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("_markov_tape_test", ROOT / "tools" / "markov_tape.py")
assert SPEC is not None and SPEC.loader is not None
kernel = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = kernel
SPEC.loader.exec_module(kernel)


def test_transition_table_is_binary_and_closed_except_explicit_ports():
    assert len(kernel.ROWS) == 17
    assert len(kernel.MACHINE.table) == 2 * len(kernel.NAMES)
    for row in kernel.ROWS.values():
        assert len(row) == 2
        for write, move, target in row:
            assert write in (0, 1)
            assert move in (-1, 1)
            assert target in kernel.INDEX


def test_exhaustive_small_inputs_against_arithmetic_and_existing_simulator():
    ports = set()
    for g in range(41):
        for e in range(1, 16):
            result = kernel.compare(g, e, independent=True)
            ports.add(result.port)
    assert ports == {"HIT", "MISS", "EXHAUSTED"}


@pytest.mark.parametrize("g,e,expected", [
    (0, 3, "HIT"), (1, 1, "HIT"), (1, 2, "MISS"),
    (2, 1, "EXHAUSTED"), (3, 2, "EXHAUSTED"),
    (8, 5, "HIT"), (7, 5, "MISS"), (10, 5, "EXHAUSTED"),
    (24, 9, "HIT"), (23, 9, "MISS"),
])
def test_exact_partial_and_exhausted_edges(g, e, expected):
    assert kernel.compare(g, e).port == expected


@pytest.mark.parametrize("offset", [-101, -1, 0, 1, 73])
def test_translation_does_not_change_machine_behavior(offset):
    base = kernel.scan(24, 9)
    shifted = kernel.scan(24, 9, offset=offset)
    assert (shifted.port, shifted.steps, shifted.boundaries) == (base.port, base.steps, base.boundaries)
    assert shifted.head == base.head + offset
    assert shifted.tape == {p + offset: symbol for p, symbol in base.tape.items()}


def test_every_markov_pair_through_20_is_produced_by_tape_scan():
    found = {}
    for z in range(2, 21):
        pairs, _, _ = kernel.markov_pairs(z)
        assert sorted(pairs) == kernel.brute_pairs(z)
        if pairs:
            found[z] = pairs
    assert found == {2: [(1, 1)], 5: [(1, 2), (2, 1)], 13: [(1, 5), (5, 1)]}


def test_mutating_hit_to_miss_is_detected(monkeypatch):
    monkeypatch.setitem(kernel.ROWS, "check", ((0, -1, "MISS"), kernel.ROWS["check"][1]))
    with pytest.raises(AssertionError):
        kernel.compare(0, 3)


@pytest.mark.parametrize("g,e", [(0, 3), (1, 1), (2, 3), (8, 5), (7, 5), (3, 2)])
def test_seed_writer_and_exit_tags_on_existing_nql_simulator(tmp_path, g, e):
    from bb.nqltm import NqlMachine

    path = tmp_path / "rig.tm"
    path.write_text(kernel.rig_text(g, e), encoding="utf-8")
    machine = NqlMachine.load(str(path))
    assert machine.states == g + e + 2 + len(kernel.NAMES)
    result = kernel.scan(g, e)
    halted, steps, tape, head, _ = machine.run(100_000)
    final_move = -1 if result.port == "MISS" else 1
    assert halted
    assert steps == result.steps + (g + 2 * e + 1) + 1
    assert head == result.head + g + final_move
    assert tape == {p + g: symbol for p, symbol in result.tape.items()}


def test_timeout_is_not_reported_as_no_hit():
    with pytest.raises(TimeoutError, match="exceeded 1 transitions"):
        kernel.scan(10, 5, limit=1)


@pytest.mark.parametrize("g,e", [(-1, 1), (1, 0), (0, -1)])
def test_rejects_invalid_input_domain(g, e):
    with pytest.raises(ValueError, match="requires g >= 0 and e >= 1"):
        kernel.scan(g, e)
