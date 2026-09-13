"""Exact artifact and behavioral checks for the Lean-verified coordinated-routing reduction."""
import importlib.util
from itertools import product
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem
from test_oddperfect30 import SeededRun, layout, seed

DIRECTORY = Path(ROOT) / "problems" / "oddperfect"


def machine(states):
    return NqlMachine.load(str(DIRECTORY / "machines" / f"oddperfect_hand{states}.tm"))


def test_generator_exactly_reproduces_the_29_state_table():
    spec = importlib.util.spec_from_file_location("_oddperfect29_builder", DIRECTORY / "hand_oddperfect29.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    actual = machine(29)
    assert module.build() == actual
    assert actual.states == 29 and actual.names[0] == "g2" and "STEP" not in actual.names
    assert [(name, symbol) for name, row in zip(actual.names, actual.table)
            for symbol, target in enumerate((row[2], row[5])) if target == -1] == [("ONE", 0)]


def test_divisible_excursion_shortcut_preserves_arbitrary_local_contexts():
    old, new = machine(30), machine(29)
    positions = (-4, -3, -2, -1, 2, 3, 4, 5)
    for bits in product((0, 1), repeat=len(positions)):
        cells = {p for p, bit in zip(positions, bits) if bit}
        before = SeededRun(old, "g15", cells, 0)
        after = SeededRun(new, "g15", cells, 0)
        for _ in range(3):
            before.advance()
        after.advance()
        assert before.at("SUB") and after.at("SUB")
        assert before.cells == after.cells == cells
        assert before.head == after.head == -1


@pytest.mark.parametrize("n", list(range(3, 42, 2)) + [45, 63, 81, 105])
def test_exact_sigma_round_and_rejection_reset_match_predecessor(n):
    old, new = machine(30), machine(29)
    span = n + 1
    divisors = [d for d in range(1, n, 2) if n % d == 0]
    deduction = sum(divisors)
    budgets = {0, 1, span, min(span, deduction), min(span, deduction + 1), min(span, deduction + 2)}
    for budget in sorted(budgets):
        before, after = seed(old, n, budget), seed(new, n, budget)
        before.until(lambda r: r.at("FINAL"))
        seen = []
        while not after.at("FINAL"):
            if after.at("g15") and after.head not in after.cells:
                seen.append(after.head + 1)
            assert after.steps < 2_000_000
            after.advance()
        residual = max(0, budget - deduction)
        assert seen == divisors
        assert after.cells == before.cells == layout(span, residual)
        assert after.head == before.head == -2
        assert before.steps - after.steps == 2 * len(divisors)
        start_steps = after.steps
        if residual == 1:
            after.until(lambda r: r.state == -1, limit=2)
            assert after.steps == start_steps + 2
        else:
            after.until(lambda r: r.at("g2"))
            assert after.cells == layout(span + 2, span + 2)
            assert after.head == 1 and after.steps - start_steps == 4 * span + 13


def test_blank_boot_is_still_exactly_40_steps():
    old, new = machine(30), machine(29)
    before, after = SeededRun(old, "g2"), SeededRun(new, "g2")
    for _ in range(40):
        before.advance()
        after.advance()
    assert before.at("g2") and after.at("g2")
    assert before.cells == after.cells == layout(4, 4, start=3)
    assert before.head == after.head == 4
    halted, steps, cells, head, state = new.run(40)
    assert not halted and steps == 40
    assert (set(cells), head, state) == (after.cells, after.head, after.state)


def test_verified_bound_and_predecessors():
    problem = load_problem("oddperfect")
    placements = {p.id: p for p in problem.placements}
    for states in (29, 30, 34, 43):
        assert (placements[f"hand-{states}"].states, placements[f"hand-{states}"].status) == (states, "verified")
    assert problem.best() is placements["hand-29"]
