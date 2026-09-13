"""Finite regressions for the actual persistent-counter machine and its comparison/guard boundary."""
import importlib.util
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem
from test_oddperfect30 import SeededRun

DIRECTORY = Path(ROOT) / "problems" / "weak_collatz"
MACHINE_PATH = DIRECTORY / "machines" / "weak_collatz_hand43.tm"


def shortcut(v):
    return v // 2 if v % 2 == 0 else (3 * v + 1) // 2


def configuration(n, v, count, capacity, origin=0):
    if n < 1 or v < 1 or not 0 <= count < capacity:
        raise ValueError("requires positive n/v and 0 <= count < capacity")
    cells = ({origin - capacity - 2} | set(range(origin + count - capacity, origin - 1))
             | set(range(origin, origin + n + 1)) | set(range(origin + n + 2, origin + n + v + 3)))
    return cells, origin + n + 2


def iteration(run, limit=2_000_000):
    assert run.at("O5") and run.head in run.cells
    run.advance()
    run.until(lambda r: r.state == -1 or (r.at("O5") and r.head in r.cells), limit=limit)


def test_generator_reproduces_the_actual_43_state_table():
    spec = importlib.util.spec_from_file_location("_weakcollatz43_builder", DIRECTORY / "hand_weak_collatz43.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    actual = NqlMachine.load(str(MACHINE_PATH))
    assert module.build() == actual
    assert actual.states == 43 and actual.names[0] == "OB"
    assert [(name, symbol) for name, row in zip(actual.names, actual.table)
            for symbol, target in enumerate((row[2], row[5])) if target == -1] == [("Q6x", 0)]


@pytest.mark.parametrize("n", range(1, 13))
def test_shortcut_counter_comparison_and_full_reset(n):
    machine = NqlMachine.load(str(MACHINE_PATH))
    for v in range(1, 49):
        value = shortcut(v)
        for capacity in sorted({1, n, n + 2}):
            for count in sorted({0, min(1, capacity - 1), capacity - 1}):
                initial, head = configuration(n, v, count, capacity, origin=-7)
                run = SeededRun(machine, "O5", initial, head)
                iteration(run)
                if count and value == n:
                    expected, _ = configuration(n, n, count - 1, capacity, origin=-7)
                    assert run.state == -1 and run.cells == expected
                    assert run.head == -7 + 2 * n + 4
                else:
                    expected, head = (configuration(n, value, count - 1, capacity, origin=-7) if count else
                                      configuration(n + 1, n + 1, capacity, capacity + 1, origin=-7))
                    assert run.at("O5") and run.cells == expected and run.head == head


@pytest.mark.parametrize("n,value,count,capacity,distance", [
    (7, 14, 1, 7, 1), (5, 3, 1, 5, 1), (3, 12, 2, 3, 2),
    (3, 24, 2, 3, 3), (7, 14, 0, 7, 1), (8, 3, 2, 8, 2),
])
def test_last_permitted_hits_and_ignored_guard_hits(n, value, count, capacity, distance):
    machine = NqlMachine.load(str(MACHINE_PATH))
    cells, head = configuration(n, value, count, capacity)
    run = SeededRun(machine, "O5", cells, head)
    available = count
    for _ in range(distance):
        iteration(run)
        if available == 0 or run.state == -1:
            break
        available -= 1
    assert (run.state == -1) == (count >= distance)
    if run.state != -1:
        cells, head = configuration(n + 1, n + 1, capacity, capacity + 1)
        assert run.cells == cells and run.head == head


def test_exact_boot_including_the_uncompared_trivial_return():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "OB")
    expected = {64: (2, 2, 1, 2), 118: (2, 1, 0, 2), 213: (3, 3, 2, 3)}
    for steps in range(1, 214):
        run.advance()
        if steps in expected:
            cells, head = configuration(*expected[steps])
            assert run.at("O5") and run.cells == cells and run.head == head
    assert run.state != -1


def test_blank_rounds_compare_n_minus_one_iterates_then_reset():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "OB")
    for _ in range(213):
        run.advance()
    for n in range(3, 16):
        value = n
        for count in range(n - 1, -1, -1):
            cells, head = configuration(n, value, count, n)
            assert run.at("O5") and run.cells == cells and run.head == head
            iteration(run)
            assert run.state != -1
            value = shortcut(value)
        cells, head = configuration(n + 1, n + 1, n, n + 1)
        assert run.cells == cells and run.head == head


def test_new_verified_bound_keeps_the_51_state_predecessor():
    problem = load_problem("weak_collatz")
    placements = {p.id: p for p in problem.placements}
    assert placements["hand-43"].status == placements["hand-51"].status == "verified"
    assert problem.best() is placements["hand-43"]
