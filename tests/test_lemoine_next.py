"""Regressions for the 29-state Lemoine machine problems/lemoine/machines/lemoine_next29.tm (tools/hand_next.py).

Finite checks only (no Lean proof yet; see problems/lemoine/DESIGN_next.md): the exact table and its gadget rows against the verified 31-state table, the generator, the boot joining the seeded design, the blank-tape candidate walk against the reference order, and seeded tapes with known answers.
"""
import importlib.util
import sys
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT

ROOT_PATH = Path(ROOT)
NEXT = ROOT_PATH / "problems/lemoine/machines/lemoine_next29.tm"
HAND31 = ROOT_PATH / "problems/lemoine/machines/lemoine_hand31.tm"
START = "U2"
SEED = ("g0", "111 0 11", 0, 34)      # state, tape, head, boot length: n = 7 with q = 2


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def reference():
    return load_module("_lemoine_reference", ROOT_PATH / "problems/lemoine/reference.py")


def table(m):
    conv = lambda w, d, t: (w, "R" if d == 1 else "L", None if t == -1 else m.names[t])
    return {name: (conv(*row[:3]), conv(*row[3:])) for name, row in zip(m.names, m.table)}


def cells(spec):
    return {i for i, c in enumerate(spec.replace(" ", "")) if c == "1"}


class Run:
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
        lo = hi = self.head
        while self.tape.get(lo - 1, 0):
            lo -= 1
        while self.tape.get(hi + 1, 0):
            hi += 1
        return hi - lo + 1

    def blocks(self):
        out = []
        for c in sorted(c for c in self.tape if self.tape[c]):
            if out and c == out[-1][1] + 1:
                out[-1][1] = c
            else:
                out.append([c, c])
        return [hi - lo + 1 for lo, hi in out]

    def config(self):
        return self.state, frozenset(p - self.head for p, v in self.tape.items() if v)

    def tests(self, steps, entries):
        out = []
        while self.steps < steps and not self.halted:
            if (self.state, self.read()) in entries:
                out.append(self.block())
            self.step()
        return out


def machine():
    return NqlMachine.load(str(NEXT))


# ---------------------------------------------------------------- table

def test_stored_table_shape():
    m = machine()
    assert m.states == 29 and m.names[0] == START
    T = table(m)
    assert [(q, s) for q, rows in T.items() for s in (0, 1) if rows[s][2] is None] == [("F3", 0)]
    assert all(f"g{i}" in T for i in (*range(16), 18, 19))
    assert "PR" not in T and "X1" not in T


def test_gadget_rows_match_the_verified_31_state_table():
    """The 18 gadget states are those of lemoine_hand31 except the exits (g2, g3 on 0 step into g0 instead of PR) and the two rows the test never reads (g0 on 0: both prime; g9 on 1: boot)."""
    T, T31 = table(machine()), table(NqlMachine.load(str(HAND31)))
    for g in (f"g{i}" for i in (*range(16), 18, 19)):
        for s in (0, 1):
            if (g, s) in {("g0", 0), ("g9", 1)}:
                continue
            w, d, nxt = T31[g][s]
            if (g, s) in {("g2", 0), ("g3", 0)}:
                assert (w, d, nxt) == (0, "R", "PR") and T[g][s] == (0, "R", "g0")
            else:
                assert T[g][s] == (w, d, nxt), (g, s)
    assert T["g0"][0] == (0, "L", "Z1")
    # the composite path is the 31-state machine's (CR merged into Z1)
    for q in ("comp", "CL", "CR2", "F2", "F3"):
        assert T[q] == tuple((w, d, {"X5": "Z1"}.get(n, n)) for w, d, n in T31[q]), q


def test_generator_reproduces_stored_table(tmp_path):
    h = load_module("_hand_next", ROOT_PATH / "tools/hand_next.py")
    M, start = h.final()
    out = tmp_path / "m.tm"
    assert h.emit(M, start, out) == 29
    assert NqlMachine.load(str(out)) == machine()
    # the design's own claim: 30 states, one half-merge
    assert len(h.lemoine_next(fill_first=True)) == 30


# ---------------------------------------------------------------- boot

def test_blank_tape_boot_joins_the_seeded_run():
    m = machine()
    state, tape, head, boot = SEED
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
    joined = Run(m, state, cells(tape), head)
    while joined.config() != blank.config():
        joined.step()
    for _ in range(20_000):
        blank.step(); joined.step()
        assert blank.config() == joined.config()


# ---------------------------------------------------------------- candidate walk

def test_blank_walk_is_the_reference_order():
    m = machine()
    ref = reference()
    tested = Run(m).tests(6_000_000, {("g0", 1)})
    expected, n = [], 7
    while len(expected) < len(tested) + 20:
        expected += list(ref.tests(n)); n += 2
    assert len(tested) > 40
    assert tested == expected[: len(tested)]
    assert tested[-1] >= 41


# ---------------------------------------------------------------- seeded answers

@pytest.mark.parametrize("p, q, halts", [
    (3, 1, True),       # n = 5: 3 + 2·1 and 1 + 2·2 both fail
    (1, 1, True),       # n = 3
    (5, 1, False),      # n = 7: 3 + 2·2
    (11, 4, False),     # n = 19: 4 fails, then 9 + 2·5 fails, then 7 + 2·6 fails, 5 + 2·7
    (9, 3, False),      # n = 15: 9 fails, 7 + 2·4 fails, 5 + 2·5 ✓
])
def test_seeded_n(p, q, halts):
    m = machine()
    ref = reference()
    run = Run(m, "g0", cells("1" * p + "0" + "1" * q), 0)
    n = p + 2 * q
    # the success is g0 reading the blank beyond q (both prime), the start of NEXT
    while not run.halted and not (run.steps and run.state == "g0" and run.read() == 0):
        run.step()
        assert run.steps < 3_000_000
    assert run.halted == halts
    if not halts:
        rep = next((n - 2 * r, r) for r in range(q, n) if ref.is_prime(n - 2 * r) and ref.is_prime(r))
        assert run.blocks() == list(rep)


def test_next_advances_n_with_q_reset_to_2():
    """From a pair (p, q) of primes the next test entered on the tape's first cell sees 1^(p + 2q - 2) 0 11: n + 2 with q = 2."""
    m = machine()
    for p, q in [(3, 2), (5, 2), (7, 2), (3, 5), (13, 3)]:
        run = Run(m, "g0", cells("1" * p + "0" + "1" * q), 0)
        run.step()
        while not (run.state == "g0" and run.read() == 1 and run.head == min(c for c in run.tape if run.tape[c])):
            assert run.step() and run.steps < 100_000
        assert run.blocks() == [p + 2 * q - 2, 2]
