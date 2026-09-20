"""Regressions for the two prime-gadget machines Oppermann 29 and Lemoine 31 (tools/hand.py).

Finite checks complementing the Lean proofs (lean/BBRank/Oppermann29, lean/BBRank/Lemoine31): exact tables, the boots joining the seeded designs, blank-tape candidate walks against the reference algorithms, and seeded tapes with known answers. The committed Lean tables are checked against the .tm artifacts in test_tm_to_lean.py.
"""
import importlib.util
import sys
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem

ROOT_PATH = Path(ROOT)
GADGET_SOURCE = ROOT_PATH / "resources/goldbach_tm/GoldbachTm/Tm25/TuringMachine25.lean"


def load_reference(problem):
    spec = importlib.util.spec_from_file_location(f"_{problem}_reference", ROOT_PATH / "problems" / problem / "reference.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


PLACEMENT_IDS = {"oppermann": "hand-29", "lemoine": "hand-31"}


def machine(problem):
    """The tools/hand.py tables these regressions were written for (smaller verified successors exist alongside them)."""
    placement = {p.id: p for p in load_problem(problem).placements}[PLACEMENT_IDS[problem]]
    return NqlMachine.load(str(ROOT_PATH / "problems" / problem / placement.machine)), placement


def table(m):
    """{name: ((w, d, next), (w, d, next))} with next None for HALT, as tools/hand.py writes them."""
    conv = lambda w, d, t: (w, "R" if d == 1 else "L", None if t == -1 else m.names[t])
    return {name: (conv(*row[:3]), conv(*row[3:])) for name, row in zip(m.names, m.table)}


class Run:
    """A sparse-tape simulation of a named table from any configuration."""

    def __init__(self, m, state=None, cells=(), head=0):
        self.T = table(m)
        self.state = state or m.names[0]
        self.tape = {c: 1 for c in cells}
        self.head = head
        self.steps = 0
        self.halted = False

    def read(self):
        return self.tape.get(self.head, 0)

    def step(self):
        w, d, nxt = self.T[self.state][self.read()]
        self.tape[self.head] = w
        self.head += 1 if d == "R" else -1
        self.steps += 1
        if nxt is None:
            self.halted = True
        else:
            self.state = nxt
        return not self.halted

    def block(self):
        """Length of the block of ones under the head."""
        lo = hi = self.head
        while self.tape.get(lo - 1, 0):
            lo -= 1
        while self.tape.get(hi + 1, 0):
            hi += 1
        return hi - lo + 1

    def config(self):
        return self.state, frozenset(p - self.head for p, v in self.tape.items() if v)

    def tests(self, steps, entries):
        """Blocks tested within `steps` steps: entries are (state, symbol) pairs that start a primality test."""
        out = []
        while self.steps < steps and not self.halted:
            if (self.state, self.read()) in entries:
                out.append(self.block())
            self.step()
        return out


def cells(spec):
    return {i for i, c in enumerate(spec.replace(" ", "")) if c == "1"}


# ---------------------------------------------------------------- tables

@pytest.mark.parametrize("problem, states, start, halting", [
    ("oppermann", 29, "H5", [("Y", 0)]),
    ("lemoine", 31, "g19", [("F3", 0)]),
])
def test_stored_table_shape(problem, states, start, halting):
    m, placement = machine(problem)
    assert (placement.method, placement.status, placement.states) == ("hand", "verified", states)
    assert m.states == states and m.names[0] == start
    assert [(name, s) for name, row in zip(m.names, m.table) for s, t in enumerate((row[2], row[5])) if t == -1] == halting
    T = table(m)
    gadget = [f"g{i}" for i in (*range(16), 18, 19)]
    assert all(g in T for g in gadget)


@pytest.mark.skipif(not GADGET_SOURCE.is_file(), reason="the pinned goldbach_tm checkout is not installed")
@pytest.mark.parametrize("problem", ["oppermann", "lemoine"])
def test_generator_reproduces_stored_table(problem, tmp_path):
    sys.path.insert(0, str(ROOT_PATH / "tools"))
    try:
        import hand
    finally:
        sys.path.pop(0)
    M, start = hand.build(problem)
    out = tmp_path / "m.tm"
    assert hand.emit(M, start, out) == machine(problem)[1].states
    m, placement = machine(problem)
    assert NqlMachine.load(str(out)) == m
    # the gadget rows are those of Tm25 except the exits and the two free rows
    T = table(m)
    G = hand.gadget_states()
    for g, rows in G.items():
        for s in (0, 1):
            w, d, nxt = rows[s]
            if nxt.startswith("UNUSED") or nxt in ("prime",):
                continue
            assert T[g][s][:2] == (w, d), (g, s)
            assert T[g][s][2] == nxt or nxt == "comp", (g, s)


# ---------------------------------------------------------------- boots

SEEDS = {
    "oppermann": ("g0", "111 0 1 0 11", 4, 24),
    "lemoine": ("g0", "11111 0 1", 0, 29),
}


@pytest.mark.parametrize("problem", ["oppermann", "lemoine"])
def test_blank_tape_boot_joins_the_seeded_run(problem):
    m, _ = machine(problem)
    state, tape, head, boot = SEEDS[problem]
    seeded = Run(m, state, cells(tape), head)
    configs = set()
    for _ in range(5_000):
        configs.add(seeded.config())
        assert seeded.step()
    blank = Run(m)
    for _ in range(boot):
        assert blank.config() not in configs
        assert blank.step()
    assert blank.config() in configs
    # and from there the two runs coincide step for step
    joined = Run(m, state, cells(tape), head)
    while joined.config() != blank.config():
        joined.step()
    for _ in range(20_000):
        blank.step(); joined.step()
        assert blank.config() == joined.config()


# ---------------------------------------------------------------- candidate walks

def oppermann_walk(ref, k_max):
    """Blocks tested from the blank tape: 3, then per interval k its left end and the candidates up to the first prime."""
    seq = [3]
    for k in range(4, k_max + 1):
        seq.append(ref.quarter_square(k))
        for c in range(ref.quarter_square(k) + 1, ref.quarter_square(k + 1)):
            seq.append(c)
            if ref.is_prime(c):
                break
        else:
            raise AssertionError(f"no prime in interval {k}")
    return seq


def test_oppermann_blank_walk_is_the_quarter_square_search():
    m, _ = machine("oppermann")
    ref = load_reference("oppermann")
    tested = Run(m).tests(6_000_000, {("g0", 1)})
    expected = oppermann_walk(ref, 60)
    assert len(tested) > 30
    assert tested == expected[: len(tested)]
    assert tested[-1] >= 100


def test_lemoine_blank_walk_is_the_reference_order():
    m, _ = machine("lemoine")
    ref = load_reference("lemoine")
    tested = Run(m).tests(6_000_000, {("g0", 1), ("PR", 1)})
    expected, n = [], 7
    while len(expected) < len(tested) + 20:
        expected += list(ref.tests(n)); n += 2
    assert len(tested) > 40
    assert tested == expected[: len(tested)]
    assert tested[-1] >= 41                    # p for n >= 45 has been reached


# ---------------------------------------------------------------- seeded answers

@pytest.mark.parametrize("m_, a, halts", [
    (24, 3, True),      # 24..27 composite, right end 28
    (24, 4, True),      # 24..28 composite, right end 29
    (24, 5, False),     # 29 is prime
    (90, 6, True),      # 90..96 composite (right end 97)
    (90, 7, False),     # 97 is prime
    (1, 0, True),       # a = 0 with a composite candidate halts at once
])
def test_oppermann_seeded_intervals(m_, a, halts):
    m, _ = machine("oppermann")
    L = 5
    tape = "1" * L + "0" + "1" * m_ + "0" + "1" * a
    run = Run(m, "g0", cells(tape), L + 1)
    while not run.halted and run.state != "H8":
        assert run.step() or halts
        assert run.steps < 3_000_000
    assert run.halted == halts
    if not halts:
        # the fill: m + a + 1 ones after the separator, and the left block untouched
        assert all(run.tape.get(p, 0) for p in range(L + 1, L + 1 + m_ + a + 1))
        assert all(run.tape.get(p, 0) for p in range(L)) and not run.tape.get(L, 0)


@pytest.mark.parametrize("p, q, halts", [
    (3, 1, True),       # n = 5: 3 + 2·1 and 1 + 2·2 both fail
    (1, 1, True),       # n = 3
    (5, 1, False),      # n = 7: 3 + 2·2
    (11, 4, False),     # n = 19: 4 fails, then 9 + 2·5 fails, then 7 + 2·6 fails, 5 + 2·7
    (9, 3, False),      # n = 15: 9 fails, 7 + 2·4 fails, 5 + 2·5 ✓
])
def test_lemoine_seeded_n(p, q, halts):
    m, _ = machine("lemoine")
    ref = load_reference("lemoine")
    run = Run(m, "g0", cells("1" * p + "0" + "1" * q), 0)
    n = p + 2 * q
    while not run.halted and run.state != "X1":
        run.step()
        assert run.steps < 3_000_000
    assert run.halted == halts
    if not halts:
        # the success is the reference's representation reached from this q onward
        rep = next((n - 2 * r, r) for r in range(q, n) if ref.is_prime(n - 2 * r) and ref.is_prime(r))
        ones = sorted(run.tape)
        blocks = []
        for c in sorted(c for c in run.tape if run.tape[c]):
            if blocks and c == blocks[-1][1] + 1:
                blocks[-1][1] = c
            else:
                blocks.append([c, c])
        assert [hi - lo + 1 for lo, hi in blocks] == list(rep)
