"""Reproduction and finite behavioral regressions for the separately Lean-verified 34-state machine."""
import importlib.util
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem

DIRECTORY = Path(ROOT) / "problems" / "oddperfect"
MACHINE_PATH = DIRECTORY / "machines" / "oddperfect_hand34.tm"


class SeededRun:
    def __init__(self, machine, state, cells=(), head=0):
        self.machine = machine
        self.state = machine.names.index(state)
        self.cells = set(cells)
        self.head = head
        self.steps = 0

    def advance(self):
        assert self.state != -1, "unexpected early halt"
        row = self.machine.table[self.state]
        base = 3 if self.head in self.cells else 0
        write, direction, target = row[base:base + 3]
        if write:
            self.cells.add(self.head)
        else:
            self.cells.discard(self.head)
        self.head += direction
        self.state = target
        self.steps += 1

    def until(self, predicate, limit=1_000_000):
        end = self.steps + limit
        while not predicate(self):
            assert self.steps < end, "step limit is not evidence of a nonhalting outcome"
            self.advance()

    def at(self, name):
        return self.state == self.machine.names.index(name)


def layout(start, n, budget):
    return set(range(start, start + n)) | set(range(start - budget - 1, start - 1))


def test_self_contained_generator_reproduces_stored_table():
    spec = importlib.util.spec_from_file_location("_oddperfect34_builder", DIRECTORY / "hand_oddperfect34.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    actual = NqlMachine.load(str(MACHINE_PATH))
    assert module.build() == actual
    assert actual.states == 34 and actual.names[0] == "g11"
    assert [(name, symbol) for name, row in zip(actual.names, actual.table)
            for symbol, target in enumerate((row[2], row[5])) if target == -1] == [("ONE", 0)]


@pytest.mark.parametrize("n", range(3, 41))
def test_divisor_sum_saturation_decision_and_complete_reset(n):
    machine = NqlMachine.load(str(MACHINE_PATH))
    deduction = sum(d for d in range(2, n) if n % d == 0)
    for budget in sorted({0, 1, n, deduction, deduction + 1, deduction + 2}):
        run = SeededRun(machine, "g2", layout(0, n, budget), 2)
        run.until(lambda r: r.at("FINAL"))
        residual = max(0, budget - deduction)
        assert run.cells == layout(0, n, residual)
        assert run.head == -2
        if residual == 1:
            run.until(lambda r: r.state == -1, limit=2)
        else:
            # g2/0 is reset dispatch, NOT the completed next-round entry.
            run.until(lambda r: r.at("g2") and r.head in r.cells)
            assert run.cells == layout(-1, n + 2, n + 2)
            assert run.head == 1
        if budget == n:
            assert (run.state == -1) == (sum(d for d in range(1, n + 1) if n % d == 0) == 2 * n)


def test_exact_boot_and_small_blank_rounds():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "g11")
    for _ in range(20):
        run.advance()
    assert run.at("FINAL") and run.head == -4 and run.cells == {-2, -1, 0}
    start = -2
    for n in range(5, 24, 2):
        run.until(lambda r: r.at("g2") and r.head in r.cells)
        start -= 1
        assert run.head == start + 2
        assert run.cells == layout(start, n, n)
        run.until(lambda r: r.at("FINAL"))
        residual = max(0, n - sum(d for d in range(2, n) if n % d == 0))
        assert run.cells == layout(start, n, residual)
        assert run.head == start - 2


def test_independent_runner_agrees_from_blank():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "g11")
    for _ in range(25_000):
        run.advance()
    halted, steps, cells, head, state = machine.run(25_000)
    assert not halted
    assert (steps, set(cells), head, state) == (run.steps, run.cells, run.head, run.state)


def test_verified_predecessor_is_retained():
    problem = load_problem("oddperfect")
    placements = {p.id: p for p in problem.placements}
    assert (placements["hand-34"].states, placements["hand-34"].status) == (34, "verified")
    assert (placements["hand-43"].states, placements["hand-43"].status) == (43, "verified")
    assert problem.best().states <= placements["hand-34"].states
