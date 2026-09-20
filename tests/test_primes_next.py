"""Regressions for the Legendre 26 and Oppermann 28 machines (tools/hand_next_primes.py): problems/legendre/machines/legendre_next26.tm and problems/oppermann/machines/oppermann_next28.tm.

Finite checks only (no Lean proof yet; see problems/oppermann/DESIGN_next.md): the tables against the verified 29-state tables row by row (the machines are the 29-state machines with half-used states merged, Legendre's H5 identified with g19, and a new boot), the generator, the boot joining the steady-state seeded run, the blank-tape candidate walk against the reference algorithms, and seeded intervals with known answers.
"""
import importlib.util
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT

ROOT_PATH = Path(ROOT)
GADGET = [f"g{i}" for i in (*range(16), 18, 19)]

# problem: (new machine, verified 29-state machine, merged (kept, absorbed) half pairs, (kept, absorbed) equal states, start, boot rows, steady-state seed (state, tape, head), boot length, blocks the boot tests before the seed)
CASES = {
    "legendre": dict(
        path="problems/legendre/machines/legendre_next26.tm", hand="problems/legendre/machines/legendre_hand29.tm",
        states=26, pairs=[("g9", "g1"), ("H6", "g2")], equal=[("g19", "H5")], start="g18", boot={("g0", 0): (0, "L", "H9")},
        seed=("g0", "111 0 1111 0 1111", 4), boot_steps=64, boot_tests=[3], first=4),
    "oppermann": dict(
        path="problems/oppermann/machines/oppermann_next28.tm", hand="problems/oppermann/machines/oppermann_hand29.tm",
        states=28, pairs=[("g9", "g1")], equal=[], start="g18", boot={("g0", 0): (0, "L", "g5"), ("g2", 0): (0, "L", "H3")},
        seed=("g0", "1111 0 1111 0 1", 5), boot_steps=57, boot_tests=[], first=4),
}
PROBLEMS = sorted(CASES)


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def reference(problem):
    return load_module(f"_{problem}_reference", ROOT_PATH / "problems" / problem / "reference.py")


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

    def config(self):
        return self.state, frozenset(p - self.head for p, v in self.tape.items() if v)

    def tests(self, steps, entries):
        out = []
        while self.steps < steps and not self.halted:
            if (self.state, self.read()) in entries:
                out.append(self.block())
            self.step()
        return out


def machine(problem):
    return NqlMachine.load(str(ROOT_PATH / CASES[problem]["path"]))


# ---------------------------------------------------------------- tables

@pytest.mark.parametrize("problem", PROBLEMS)
def test_stored_table_shape(problem):
    c = CASES[problem]
    m = machine(problem)
    assert m.states == c["states"] and m.names[0] == c["start"]
    T = table(m)
    assert [(q, s) for q, rows in T.items() for s in (0, 1) if rows[s][2] is None] == [("Y", 0)]
    absorbed = {b for _, b in c["pairs"] + c["equal"]}
    assert all(g in T for g in GADGET if g not in absorbed) and not any(g in T for g in absorbed)


@pytest.mark.parametrize("problem", PROBLEMS)
def test_table_is_the_verified_29_state_table_with_merges(problem):
    """Every row of the new table is a row of the verified 29-state table under the merge renaming, except the boot rows: a half-merged state carries its own row on 0 and the absorbed state's row on 1; an equal-state merge (Legendre's H5 into g19) changes no row at all."""
    c = CASES[problem]
    T, T29 = table(machine(problem)), table(NqlMachine.load(str(ROOT_PATH / c["hand"])))
    ren = {b: a for a, b in c["pairs"] + c["equal"]}
    fix = lambda r: (r[0], r[1], ren.get(r[2], r[2]))
    for q, rows in T.items():
        for s in (0, 1):
            if (q, s) in c["boot"]:
                assert rows[s] == c["boot"][(q, s)], (q, s)
                continue
            src = q if s == 0 else dict(c["pairs"]).get(q, q)
            assert rows[s] == fix(T29[src][s]), (q, s, src)
    for a, b in c["equal"]:
        assert tuple(fix(r) for r in T29[a]) == tuple(fix(r) for r in T29[b]), (a, b)
    assert set(T) == set(T29) - set(ren)


@pytest.mark.parametrize("problem", PROBLEMS)
def test_generator_reproduces_stored_table(problem, tmp_path):
    h = load_module("_hand_next_primes", ROOT_PATH / "tools/hand_next_primes.py")
    M, start, _ = h.final(problem)
    out = tmp_path / "m.tm"
    assert h.emit(M, start, out) == CASES[problem]["states"]
    assert NqlMachine.load(str(out)) == machine(problem)


@pytest.mark.parametrize("problem", PROBLEMS)
def test_merged_rows_are_never_read_in_the_steady_state(problem):
    """From the steady-state seed the 29-state machine never reads the absorbed states' rows on 0 (the tests of the blocks 1 and 2) or the kept states' rows on 1, so the merged machine runs the same steps."""
    c = CASES[problem]
    m29 = NqlMachine.load(str(ROOT_PATH / c["hand"]))
    state, tape, head = c["seed"]
    run = Run(m29, state, cells(tape), head)
    read = set()
    for _ in range(3_000_000):
        read.add((run.state, run.read()))
        assert run.step()
    for kept, absorbed in c["pairs"]:
        assert (absorbed, 0) not in read and (kept, 1) not in read
    assert ("g0", 0) not in read


# ---------------------------------------------------------------- boot

@pytest.mark.parametrize("problem", PROBLEMS)
def test_blank_tape_boot_joins_the_seeded_run(problem):
    c = CASES[problem]
    m = machine(problem)
    state, tape, head = c["seed"]
    seeded = Run(m, state, cells(tape), head)
    configs = set()
    for _ in range(5_000):
        configs.add(seeded.config())
        assert seeded.step()
    blank = Run(m)
    for _ in range(c["boot_steps"]):
        assert blank.config() not in configs
        assert blank.step()
    assert blank.config() in configs
    joined = Run(m, state, cells(tape), head)
    while joined.config() != blank.config():
        joined.step()
    for _ in range(20_000):
        blank.step(); joined.step()
        assert blank.config() == joined.config()


# ---------------------------------------------------------------- candidate walks

def walk(problem, ref, first, count):
    """Blocks tested from candidate `first`: per interval its left end (the composite extra candidate) then the candidates up to the first prime."""
    if problem == "legendre":
        ends = [(n + 1) ** 2 for n in range(1, 80)]
    else:
        ends = [ref.quarter_square(k) for k in range(3, 160)]
    seq = []
    for lo, hi in zip(ends, ends[1:]):
        seq.append(lo)
        for cand in range(lo + 1, hi):
            seq.append(cand)
            if ref.is_prime(cand):
                break
        else:
            raise AssertionError(f"no prime in ({lo}, {hi})")
    seq = seq[seq.index(first):]
    assert len(seq) >= count
    return seq[:count]


@pytest.mark.parametrize("problem", PROBLEMS)
def test_blank_walk_is_the_reference_search(problem):
    c = CASES[problem]
    m = machine(problem)
    ref = reference(problem)
    tested = Run(m).tests(6_000_000, {("g0", 1)})
    k = len(c["boot_tests"])
    assert len(tested) > 30
    assert tested[:k] == c["boot_tests"]
    assert tested[k:] == walk(problem, ref, c["first"], len(tested) - k)
    assert tested[-1] >= 100


# ---------------------------------------------------------------- seeded answers

@pytest.mark.parametrize("problem", PROBLEMS)
@pytest.mark.parametrize("m_, a, halts", [
    (24, 3, True),      # 24..27 composite, right end 28
    (24, 4, True),      # 24..28 composite, right end 29
    (24, 5, False),     # 29 is prime
    (90, 6, True),      # 90..96 composite (right end 97)
    (90, 7, False),     # 97 is prime
    (4, 0, True),       # a = 0 with a composite candidate halts at once
])
def test_seeded_intervals(problem, m_, a, halts):
    m = machine(problem)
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


@pytest.mark.parametrize("problem, L, m_, a, expect", [
    ("legendre", 5, 24, 5, (6, 30, 10)),       # B = 5 -> 6, m' = 30, a' = 2·5
    ("legendre", 7, 48, 5, (8, 54, 14)),       # 53 is the prime
    ("oppermann", 5, 24, 5, (6, 30, 2)),       # L = 5 -> 6, a' = floor(5/2)
    ("oppermann", 8, 60, 2, (9, 63, 4)),
])
def test_prime_exit_sets_up_the_next_interval(problem, L, m_, a, expect):
    """After the prime the next test entered on m' sees 1^(L+1) 0 1^m' 0 1^a' with m' = m + a + 1 and a' = 2L (Legendre) or floor(L/2) (Oppermann)."""
    m = machine(problem)
    run = Run(m, "g0", cells("1" * L + "0" + "1" * m_ + "0" + "1" * a), L + 1)
    seen_prime = False
    while True:
        assert run.step() and run.steps < 1_000_000
        seen_prime = seen_prime or run.state == "H8"
        if seen_prime and run.state == "g0" and run.read() == 1:
            break
    out = []
    for c in sorted(c for c in run.tape if run.tape[c]):
        if out and c == out[-1][1] + 1:
            out[-1][1] = c
        else:
            out.append([c, c])
    assert tuple(hi - lo + 1 for lo, hi in out) == expect
