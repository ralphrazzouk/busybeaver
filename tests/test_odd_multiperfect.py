"""The 31-state odd-multiperfect machine: the odd-perfect divisor ring with a wrap-around budget."""
import importlib.util
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT
from test_oddperfect30 import SeededRun

DIRECTORY = Path(ROOT) / "problems" / "odd_multiperfect"
MACHINE = DIRECTORY / "machines" / "odd_multiperfect_hand31.tm"
ODD_PERFECT = Path(ROOT) / "problems" / "oddperfect" / "machines" / "oddperfect_hand29.tm"


def layout(span, capacity, budget, start=0):
    return {start - capacity - 3} | set(range(start - budget - 1, start - 1)) | set(range(start, start + span))


def proper_sum(n):
    return sum(d for d in range(1, n) if n % d == 0)


def one_round(machine, n, capacity, limit=5_000_000):
    run = SeededRun(machine, "g2", layout(n + 1, capacity, capacity), 1)
    final = False
    while run.steps < limit:
        if run.state == -1:
            return "HALT"
        run.advance()
        if run.state == -1:
            return "HALT"
        final |= run.at("FINAL")
        if final and run.at("g2"):
            ok = run.cells == layout(n + 3, capacity + 2, capacity + 2) and run.head == 1
            return "NEXT" if ok else "BAD"
    return "LIMIT"


def test_builder_reproduces_the_table_and_keeps_the_odd_perfect_indices():
    spec = importlib.util.spec_from_file_location("_odd_multiperfect_builder", DIRECTORY / "hand_odd_multiperfect31.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert module.build() == MACHINE.read_text(encoding="utf-8")
    new, old = NqlMachine.load(str(MACHINE)), NqlMachine.load(str(ODD_PERFECT))
    assert new.states == 31 and new.names[29:] == ["F2", "F3"] and new.names[23] == "F1"
    changed = {old.names[q] for q in range(29) if q != 23 and new.table[q] != old.table[q]}
    assert changed == {"g2", "ERASE", "FINAL"}


@pytest.mark.parametrize("n", range(3, 42, 2))
def test_single_rounds_halt_exactly_when_the_capacity_divides_the_divisor_sum(n):
    machine = NqlMachine.load(str(MACHINE))
    for capacity in range(2, 19):
        want = "HALT" if proper_sum(n) % capacity == 0 else "NEXT"
        assert one_round(machine, n, capacity) == want, (n, capacity)


def test_blank_run_enters_every_odd_candidate_with_capacity_n():
    machine = NqlMachine.load(str(MACHINE))
    run = SeededRun(machine, "g2", set(), 0)
    origin, n, final = None, 3, False
    while n <= 31:
        run.advance()
        assert run.state != -1
        final |= run.at("FINAL")
        if run.at("g2") and (final or origin is None):
            start = run.head - 1
            if run.cells == layout(n + 1, n, n, start):
                origin = start if origin is None else origin
                assert start == origin
                n, final = n + 2, False
    assert run.steps > 35
