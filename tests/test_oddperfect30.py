"""Finite regressions complementing the actual 30-state Lean proof; the arithmetic domain is odd-only."""
import importlib.util
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem

DIRECTORY = Path(ROOT) / "problems" / "oddperfect"
MACHINE_PATH = DIRECTORY / "machines" / "oddperfect_hand30.tm"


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

    def until(self, predicate, limit=2_000_000):
        end = self.steps + limit
        while not predicate(self):
            assert self.steps < end, "step limit is not evidence of a nonhalting outcome"
            self.advance()

    def at(self, name):
        return self.state == self.machine.names.index(name)


def layout(span, budget, start=0):
    if span < 2 or span % 2 or not 0 <= budget <= span:
        raise ValueError("requires even span >= 2 and 0 <= budget <= span")
    return {start - span - 3} | set(range(start - budget - 1, start - 1)) | set(range(start, start + span))


def seed(machine, n, budget):
    if n < 3 or n % 2 == 0:
        raise ValueError("requires an odd represented candidate >= 3")
    return SeededRun(machine, "g2", layout(n + 1, budget), 1)


def test_generator_reproduces_all_30_states_including_boot():
    spec = importlib.util.spec_from_file_location("_oddperfect30_builder", DIRECTORY / "hand_oddperfect30.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    actual = NqlMachine.load(str(MACHINE_PATH))
    assert module.build() == actual
    assert actual.states == 30 and actual.names[0] == "g2"
    assert [(name, symbol) for name, row in zip(actual.names, actual.table)
            for symbol, target in enumerate((row[2], row[5])) if target == -1] == [("ONE", 0)]


@pytest.mark.parametrize("n", list(range(3, 42, 2)) + [45, 63, 81, 105])
def test_odd_divisor_sum_saturation_decision_and_reset(n):
    machine = NqlMachine.load(str(MACHINE_PATH))
    span = n + 1
    divisors = [d for d in range(1, n) if n % d == 0]
    assert all(d % 2 == 1 for d in divisors)
    deduction = sum(divisors)
    budgets = {0, 1, span, min(span, deduction), min(span, deduction + 1), min(span, deduction + 2)}
    for budget in sorted(budgets):
        run = seed(machine, n, budget)
        seen = []
        while not run.at("FINAL"):
            if run.at("g4") and run.head not in run.cells:
                seen.append(run.head)
            assert run.steps < 2_000_000
            run.advance()
        residual = max(0, budget - deduction)
        assert seen == divisors
        assert run.cells == layout(span, residual)
        assert run.head == -2
        before = run.steps
        if residual == 1:
            run.until(lambda r: r.state == -1, limit=2)
            assert run.steps == before + 2
        else:
            run.until(lambda r: r.at("g2"))
            assert run.cells == layout(span + 2, span + 2)
            assert run.head == 1
            assert run.steps == before + 4 * span + 13
        if budget == span:
            assert (run.state == -1) == (deduction == n)


@pytest.mark.parametrize("span", [2, 4, 6, 40, 946, 1576])
def test_capacity_marker_refill_handles_all_rejection_shapes(span):
    machine = NqlMachine.load(str(MACHINE_PATH))
    for budget in sorted({0, 2, span // 2, span} - {1}):
        run = SeededRun(machine, "FINAL", layout(span, budget, start=-7), -9)
        run.until(lambda r: r.at("g2"), limit=4 * span + 13)
        assert run.cells == layout(span + 2, span + 2, start=-7)
        assert run.head == -6 and run.steps == 4 * span + 13


def test_blank_boot_and_first_ten_complete_rounds():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "g2")
    for _ in range(19):
        run.advance()
    assert run.at("FINAL") and run.head == 1 and run.cells == layout(2, 2, start=3)
    run.until(lambda r: r.at("g2"))
    assert run.steps == 40 and run.head == 4 and run.cells == layout(4, 4, start=3)
    for n in range(3, 23, 2):
        run.until(lambda r: r.at("FINAL"))
        deduction = sum(d for d in range(1, n) if n % d == 0)
        assert run.cells == layout(n + 1, max(0, n + 1 - deduction), start=3)
        assert run.head == 1
        run.until(lambda r: r.at("g2"))
        assert run.cells == layout(n + 3, n + 3, start=3)
        assert run.head == 4


def test_independent_python_simulator_agrees_from_blank():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "g2")
    for _ in range(25_000):
        run.advance()
    halted, steps, cells, head, state = machine.run(25_000)
    assert not halted
    assert (steps, set(cells), head, state) == (run.steps, run.cells, run.head, run.state)


@pytest.mark.parametrize("n", [0, 1, 2, 6, 28])
def test_even_perfect_numbers_are_not_valid_odd_only_arithmetic_fixtures(n):
    machine = NqlMachine.load(str(MACHINE_PATH))
    with pytest.raises(ValueError, match="odd represented candidate"):
        seed(machine, n, n + 1)


def test_new_bound_keeps_verified_predecessors():
    problem = load_problem("oddperfect")
    placements = {p.id: p for p in problem.placements}
    for states in (30, 34, 43):
        assert (placements[f"hand-{states}"].states, placements[f"hand-{states}"].status) == (states, "verified")
    assert problem.best().states <= placements["hand-30"].states
