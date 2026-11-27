"""The quasiperfect and odd almost-perfect machines: the verified odd-perfect divisor ring with its capacity marker shifted by one cell."""
import importlib.util
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT
from test_oddperfect30 import SeededRun

PROBLEMS = Path(ROOT) / "problems"
ODD_PERFECT = PROBLEMS / "oddperfect" / "machines" / "oddperfect_hand29.tm"
MACHINES = {
    "quasiperfect": (PROBLEMS / "quasiperfect", "hand_quasiperfect30.py", "quasiperfect_hand30.tm", +1, 45),
    "almost_perfect": (PROBLEMS / "almost_perfect", "hand_almost_perfect30.py", "almost_perfect_hand30.tm", -1, 36),
}


def load(name):
    directory, _, machine, _, _ = MACHINES[name]
    return NqlMachine.load(str(directory / "machines" / machine))


def layout(span, capacity, start=0):
    """Clean round entry: capacity marker, gap, full budget, separator, source of the given span."""
    return {start - capacity - 3} | set(range(start - capacity - 1, start - 1)) | set(range(start, start + span))


def proper_sum(n):
    return sum(d for d in range(1, n) if n % d == 0)


@pytest.mark.parametrize("name", sorted(MACHINES))
def test_builder_reproduces_the_table_and_changes_only_the_boot(name):
    directory, builder, machine, _, _ = MACHINES[name]
    spec = importlib.util.spec_from_file_location(f"_{name}_builder", directory / builder)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert module.build() == (directory / "machines" / machine).read_text(encoding="utf-8")
    new, old = load(name), NqlMachine.load(str(ODD_PERFECT))
    assert new.states == 30 and new.names[:29] == old.names and new.names[29] == "X"
    for q in range(29):
        assert new.table[q][3:] == old.table[q][3:]
        assert q == 0 or new.table[q][:3] == old.table[q][:3]


@pytest.mark.parametrize("offset", range(-4, 4))
def test_seeded_rounds_halt_exactly_at_the_first_offset_counterexample(offset):
    """With capacity n + 1 + offset the unchanged steady-state rows keep the layout and halt at the first odd n whose proper divisors sum to n + offset."""
    machine = load("quasiperfect")
    run = SeededRun(machine, "g2", layout(4, 4 + offset), 1)
    expected = next((n for n in range(3, 122, 2) if proper_sum(n) == n + offset), None)
    n = 3
    while n <= 121:
        final = False
        while True:
            run.advance()
            if run.state == -1:
                assert n == expected
                return
            final |= run.at("FINAL")
            if final and run.at("g2"):
                break
        n += 2
        assert run.cells == layout(n + 1, n + 1 + offset) and run.head == 1
    assert expected is None


@pytest.mark.parametrize("name", sorted(MACHINES))
def test_blank_boot_reaches_the_first_clean_entry(name):
    _, _, _, offset, boot = MACHINES[name]
    run = SeededRun(load(name), "g2", set(), 0)
    for _ in range(boot):
        run.advance()
    assert run.at("g2") and run.cells == layout(4, 4 + offset, run.head - 1)


@pytest.mark.parametrize("name", sorted(MACHINES))
def test_blank_run_enters_every_odd_candidate_with_the_shifted_layout(name):
    _, _, _, offset, _ = MACHINES[name]
    run = SeededRun(load(name), "g2", set(), 0)
    origin, n, final = None, 3, False
    while n <= 41:
        run.advance()
        assert run.state != -1
        final |= run.at("FINAL")
        if run.at("g2") and (final or origin is None):
            start = run.head - 1
            if run.cells == layout(n + 1, n + 1 + offset, start):
                origin = start if origin is None else origin
                assert start == origin
                n, final = n + 2, False
