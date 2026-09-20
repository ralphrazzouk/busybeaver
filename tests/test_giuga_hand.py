"""Finite exact-table contracts for the independent Giuga machine; not a proof."""
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem
from bb.minimize import write_nql

DIRECTORY = Path(ROOT) / "problems" / "giuga"
MACHINE_PATH = DIRECTORY / "machines" / "giuga_hand.tm"
SPEC = importlib.util.spec_from_file_location("_giuga_hand", DIRECTORY / "hand_giuga.py")
BUILDER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BUILDER)
REF_SPEC = importlib.util.spec_from_file_location("_giuga_reference", DIRECTORY / "reference.py")
REFERENCE = importlib.util.module_from_spec(REF_SPEC)
REF_SPEC.loader.exec_module(REFERENCE)


class Run:
    def __init__(self, machine, state=None, cells=(), head=0):
        self.machine = machine
        self.index = {name: i for i, name in enumerate(machine.names)}
        self.reduced = machine.states == 83
        actual = BUILDER.ALIASES.get(state, state) if self.reduced else state
        self.state = self.index[actual] if state is not None else 0
        self.cells = set(cells)
        self.head = head
        self.steps = 0

    def at(self, name):
        actual = BUILDER.ALIASES.get(name, name) if self.reduced else name
        symbol = BUILDER.ENTRY_SYMBOLS.get(name)
        return self.state == self.index[actual] and (symbol is None or int(self.head in self.cells) == symbol)

    def step(self):
        assert self.state != -1, "unexpected halt"
        row = self.machine.table[self.state]
        if not self.reduced:
            symbol = BUILDER.ENTRY_SYMBOLS.get(self.machine.names[self.state])
            assert symbol is None or int(self.head in self.cells) == symbol, "overlay entry contract violated"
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
            assert self.steps < end, ("budget exhausted", self.machine.names[self.state], self.head, sorted(self.cells))
            self.step()


def layout(n, d, q=0, *, pointer=0, start=0, phase=False):
    assert n >= 1 and d >= 1 and q >= 0 and 0 <= pointer < d
    cells = set(range(start, start + n)) | set(range(start - q - 1, start - 1))
    ring = start + n + 1
    cells |= set(range(ring, ring + d)) - {ring + pointer}
    if phase:
        cells.add(ring + d + 1)
    return cells


def prime(n):
    return n >= 2 and all(n % d for d in range(2, n))


def test_exact_table():
    actual = NqlMachine.load(str(MACHINE_PATH))
    assert BUILDER.build() == actual
    assert actual.states == 83 and actual.names[0] == "g0"
    assert [(name, symbol) for name, row in zip(actual.names, actual.table)
            for symbol, target in enumerate((row[2], row[5])) if target == -1] == [("DIV_ZERO", 0)]


@pytest.mark.parametrize("n", range(1, 26))
def test_division_arbitrary_inputs(n):
    m = NqlMachine.load(str(MACHINE_PATH))
    for d in range(1, 27):
        start = -7
        r = Run(m, "DIV", layout(n, d, start=start), start)
        r.until(lambda r: r.at("DIV_RESULT"))
        assert r.head == start + n + 1
        assert r.cells == layout(n, d, (n + d - 1) // d, pointer=(-n) % d, start=start)


@pytest.mark.parametrize("n", [1, 2, 7, 30])
def test_modulo_arbitrary_inputs(n):
    m = NqlMachine.load(str(MACHINE_PATH))
    for d in range(1, 12):
        for x in range(0, 25):
            start = -9
            r = Run(m, "MOD", layout(n, d, x, start=start, phase=True), start - x - 1)
            r.until(lambda r: r.at("MOD_RESULT"))
            assert r.head == start + n + 1
            assert r.cells == layout(n, d, x, pointer=(-x) % d, start=start, phase=True)


@pytest.mark.parametrize("p", range(2, 81))
def test_prime_gadget_preserves_arbitrary_surroundings(p):
    m = NqlMachine.load(str(MACHINE_PATH))
    start = 11
    cells = {-11, -4, 0, 2, 8} | set(range(start, start + p)) | {start + p + 2, start + p + 5}
    r = Run(m, "g0", cells, start)
    r.until(lambda r: r.at("PRIME_LEFT") or r.at("SHRINK_END"))
    assert r.at("PRIME_LEFT") == prime(p)
    assert r.cells == cells
    if prime(p):
        assert r.head == start + p - 1
    else:
        assert start <= r.head < start + p


@pytest.mark.parametrize("n", list(range(2, 81)) + [97, 121])
def test_full_candidate_decision(n):
    m = NqlMachine.load(str(MACHINE_PATH))
    r = Run(m, "DIV", layout(n, n), 0)
    tested = []
    while not r.at("NEW_N") and r.state != -1:
        if r.at("g0"):
            end = r.head
            while end in r.cells:
                end += 1
            tested.append(end - r.head)
        assert r.steps < 10_000_000
        r.step()
    expected = []
    accepted = True
    for d in range(n, 1, -1):
        if n % d:
            continue
        expected.append(d)
        if prime(d) and (n == d or (n // d - 1) % d or (n // d - 1) % (d - 1)):
            accepted = False
            break
    assert tested == expected
    assert accepted == (not prime(n) and sum(pow(a, n - 1, n) for a in range(1, n)) % n == n - 1)
    assert (r.state == -1) == accepted
    if not accepted:
        assert r.cells == set(range(n)) and r.head == -1
        r.step()
        r.until(lambda r: r.at("DIV"))
        assert r.head == -1
        assert r.cells == layout(n + 1, n + 1, start=-1)


def test_blank_sequence():
    m = NqlMachine.load(str(MACHINE_PATH))
    r = Run(m)
    r.until(lambda r: r.at("DIV"))
    assert r.steps == 24 and r.head == 0 and r.cells == {0, 1, 4}
    for n in range(2, 81):
        r.until(lambda r: r.at("DIV"))
        assert r.head == 2 - n
        assert r.cells == layout(n, n, start=2 - n)
        r.until(lambda r: r.at("NEW_N"))
        assert r.cells == set(range(2 - n, 2))
        r.step()
    assert r.steps == 14_092_112 and r.at("COPY_LEFT")
    assert r.head == -80 and r.cells == set(range(-79, 2))
    print(f"blank: completed n=2..80 in {r.steps} steps")


def decode_halt(run):
    """Decode only the accepting endpoint, checking the whole tape and both copies of n."""
    assert run.state == -1
    ring = run.head - 2
    assert ring in run.cells and ring - 1 not in run.cells
    left = ring - 2
    while left in run.cells:
        left -= 1
    n = ring - 2 - left
    end_q = left - 1
    first_q = end_q
    while first_q in run.cells:
        first_q -= 1
    quotient = end_q - first_q
    assert n >= 1 and quotient == n
    assert run.cells == set(range(left + 1, ring - 1)) | set(range(first_q + 1, end_q + 1)) | {ring}
    return n


@pytest.mark.parametrize("kwargs,witness", [({"require_composite": False}, 2), ({"korselt": False}, 30)])
def test_halting_variants(kwargs, witness):
    m = BUILDER.build(**kwargs)
    r = Run(m)
    r.until(lambda r: r.state == -1, limit=10_000_000)
    assert decode_halt(r) == witness
    start = 2 - witness
    assert r.cells == set(range(start, 2)) | set(range(start - witness - 1, start - 1)) | {3}
    assert r.head == 5
    assert r.steps == (133 if witness == 2 else 362_859)
    assert prime(witness) if witness == 2 else REFERENCE.ordinary_giuga(witness)
    print(f"rig {kwargs}: witness={witness}, steps={r.steps}, states={m.states}")


@pytest.mark.parametrize("reduced", [False, True])
@pytest.mark.parametrize("n", [1, 4, 30])
def test_both_divisor_conditions_and_complete_stage_reset(n, reduced):
    m = NqlMachine.load(str(MACHINE_PATH)) if reduced else BUILDER.build(reduced=False)
    for p in range(2, 12):
        for q in sorted(set(range(1, 21)) | {p * (p - 1) + 1, 2 * p * (p - 1) + 1}):
            start = -8
            ring = start + n + 1
            r = Run(m, "PRIME_LEFT", layout(n, p, q, start=start) | {ring}, ring + p - 1)
            remainders = []
            while not r.at("NEW_N") and not r.at("DIV"):
                if r.at("MOD_RESULT"):
                    pointer = next(i for i in range(p - len(remainders)) if ring + i not in r.cells)
                    remainders.append(pointer)
                assert r.steps < 2_000_000
                r.step()
            x = q - 1
            expected = [] if q == 1 else [(-x) % p]
            if q > 1 and x % p == 0:
                expected.append((-x) % (p - 1))
            assert remainders == expected
            passed = q > 1 and x % p == 0 and x % (p - 1) == 0
            assert r.at("DIV") == passed
            if passed:
                assert r.head == start and r.cells == layout(n, p - 1, start=start)
            else:
                assert r.head == start - 1 and r.cells == set(range(start, start + n))


@pytest.mark.parametrize("n", [1, 2, 7, 30])
def test_rejection_clears_every_pointer_position_and_phase_marker(n):
    m = NqlMachine.load(str(MACHINE_PATH))
    for d in range(1, 11):
        for pointer in range(d):
            for q in (0, 1, 5):
                for phase in (False, True):
                    start = 9
                    r = Run(m, "REJECT_D", layout(n, d, q, pointer=pointer, start=start, phase=phase), start + n + 1)
                    r.until(lambda r: r.at("NEW_N"))
                    assert r.head == start - 1 and r.cells == set(range(start, start + n))
                    r.step()
                    r.until(lambda r: r.at("DIV"))
                    assert r.head == start - 1 and r.cells == layout(n + 1, n + 1, start=start - 1)


@pytest.mark.parametrize("n", [1, 3, 8])
def test_nondivisor_shrink_and_quotient_clear(n):
    m = NqlMachine.load(str(MACHINE_PATH))
    for d in range(2, 13):
        for pointer in range(1, d):
            for q in (0, 1, 7):
                r = Run(m, "DIV_RESULT", layout(n, d, q, pointer=pointer), n + 1)
                r.until(lambda r: r.at("DIV"))
                assert r.head == 0 and r.cells == layout(n, d - 1)


@pytest.mark.parametrize("n", range(1, 31))
def test_copy_initialization_and_accepting_endpoint(n):
    m = NqlMachine.load(str(MACHINE_PATH))
    start = -11
    r = Run(m, "COPY", set(range(start, start + n)), start)
    r.until(lambda r: r.at("DIV"))
    assert r.head == start and r.cells == layout(n, n, start=start)
    r = Run(m, "DIV_RESULT", layout(n, 1, n, start=start), start + n + 1)
    r.until(lambda r: r.state == -1, limit=2)
    assert r.steps == 2 and r.head == start + n + 3
    assert r.cells == layout(n, 1, n, start=start) | {start + n + 1}


def test_thirty_passes_giuga_but_fails_korselt_in_the_actual_table():
    m = NqlMachine.load(str(MACHINE_PATH))
    r = Run(m, "DIV", layout(30, 30), 0)
    r.until(lambda r: r.at("MOD_RESULT"))
    assert r.cells == layout(30, 5, 5)
    r.step()
    r.until(lambda r: r.at("MOD_RESULT"))
    assert r.cells == layout(30, 4, 5, pointer=3, phase=True)
    r.until(lambda r: r.at("NEW_N"))
    assert r.cells == set(range(30))
    assert REFERENCE.ordinary_giuga(30) and not REFERENCE.divisor_criterion(30)
    assert sum(pow(a, 29, 30) for a in range(1, 30)) % 30 == 15


def test_divisor_reference_matches_independent_power_sums():
    for n in list(range(2, 501)) + [561, 858, 1105, 1722, 1729]:
        residue = sum(pow(a, n - 1, n) for a in range(1, n)) % n
        assert REFERENCE.divisor_criterion(n) == (residue == n - 1)
        factors = REFERENCE.prime_divisors(n)
        for p in factors:
            assert prime(p) and n % p == 0
            assert ((n - 1) % (p - 1) == 0) == ((n // p - 1) % (p - 1) == 0)
        assert all((n // p - 1) % p == 0 for p in factors) == all(n % (p * p) != 0 and (n // p - 1) % p == 0 for p in factors)
    for n in (30, 858, 1722):
        assert REFERENCE.ordinary_giuga(n) and not REFERENCE.divisor_criterion(n)
    for n in (561, 1105, 1729):
        assert all(n % (p * p) != 0 and (n - 1) % (p - 1) == 0 for p in REFERENCE.prime_divisors(n))
        assert not REFERENCE.divisor_criterion(n)
    for n in range(2, 31):
        assert REFERENCE.power_sum_mod(n) == sum(pow(a, n - 1, n) for a in range(1, n)) % n
    for n in (0, 1, -5):
        with pytest.raises(ValueError, match="n >= 2"):
            REFERENCE.divisor_criterion(n)


def named_row(machine, name, symbol):
    row = machine.table[machine.names.index(name)]
    b = 3 * symbol
    return row[b], row[b + 1], None if row[b + 2] == -1 else machine.names[row[b + 2]]


def test_overlay_preserves_every_contractual_transition():
    for kwargs in ({}, {"korselt": False}, {"require_composite": False}):
        raw, small = BUILDER.build(reduced=False, **kwargs), BUILDER.build(**kwargs)
        assert raw.states == 93 and small.states == 83
        for name in raw.names:
            symbols = [BUILDER.ENTRY_SYMBOLS[name]] if name in BUILDER.ENTRY_SYMBOLS else (0, 1)
            for symbol in symbols:
                w, d, target = named_row(raw, name, symbol)
                actual_name = BUILDER.ALIASES.get(name, name)
                assert named_row(small, actual_name, symbol) == (w, d, BUILDER.ALIASES.get(target, target))


@pytest.mark.parametrize("kwargs,budget", [({}, 200_000), ({"require_composite": False}, 133), ({"korselt": False}, 362_859)])
def test_overlay_blank_lockstep_and_entry_symbols(kwargs, budget):
    raw, small = Run(BUILDER.build(reduced=False, **kwargs)), Run(BUILDER.build(**kwargs))
    for _ in range(budget):
        raw.step()
        small.step()
        assert (raw.cells, raw.head) == (small.cells, small.head)
        name = None if raw.state == -1 else raw.machine.names[raw.state]
        actual = None if small.state == -1 else small.machine.names[small.state]
        assert actual == BUILDER.ALIASES.get(name, name)
    assert (raw.state == -1) == bool(kwargs)


NATIVE = Path(ROOT) / "tools" / "tmrun" / ("tmrun.exe" if os.name == "nt" else "tmrun")
NATIVE_SOURCE = NATIVE.with_name("tmrun.rs")
NATIVE_READY = NATIVE.is_file() and NATIVE.stat().st_mtime_ns >= NATIVE_SOURCE.stat().st_mtime_ns


@pytest.mark.skipif(not NATIVE_READY, reason="no current prebuilt native simulator; this test never writes shared tools")
@pytest.mark.parametrize("kwargs,budget", [({}, 100_000), ({"require_composite": False}, 1000), ({"korselt": False}, 400_000)])
def test_native_agrees_on_actual_table_and_halting_variants(kwargs, budget, tmp_path):
    m = BUILDER.build(**kwargs)
    path = MACHINE_PATH
    if kwargs:
        path = tmp_path / "variant.tm"
        write_nql(m, str(path))
    out = subprocess.run([str(NATIVE), str(path), str(budget)], check=True, capture_output=True, text=True, timeout=30)
    fields = dict(line.split(" ", 1) for line in out.stdout.splitlines())
    origin, bits = fields["tape"].split(" ", 1)
    cells = {int(origin) + i for i, bit in enumerate(bits) if bit == "1"}
    halted, steps, expected, head, _ = m.run(budget)
    assert (fields["halted"] == "1", int(fields["steps"]), cells, int(fields["head"])) == (halted, steps, set(expected), head)


@pytest.mark.skipif(not NATIVE_READY, reason="no current prebuilt native simulator; this test never writes shared tools")
def test_native_reaches_the_exact_completed_round_eighty_checkpoint():
    out = subprocess.run([str(NATIVE), str(MACHINE_PATH), "14092112"], check=True, capture_output=True, text=True, timeout=30)
    assert out.stdout.splitlines() == ["halted 0", "steps 14092112", "head -80", "tape -79 " + "1" * 81]


def test_predecessor_bytes_and_verified_metadata():
    for path, digest in ((DIRECTORY / "giuga_tme.py", "4dbc8eba588b3446de95b9fa74610a1d64bc565b6966c5c44f4f81b5f3a8cca5"),
                         (DIRECTORY / "machines" / "giuga_tme.tm", "19a064010480798be34e4af8c7150942f939b7471e3fcaa72a124487ba6066ba")):
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
    assert NqlMachine.load(str(DIRECTORY / "machines" / "giuga_tme.tm")).states == 187
    problem = load_problem("giuga")
    verified = {p.id: p for p in problem.placements}["hand-83"]
    assert (verified.states, verified.symbols, verified.method, verified.status) == (83, 2, "hand", "verified")
    assert verified.machine == "machines/giuga_hand.tm" and verified.source == "hand_giuga.py"
    assert any(p.id == "tme-187" for p in problem.placements)


def test_independent_simulator_agrees():
    m = NqlMachine.load(str(MACHINE_PATH))
    r = Run(m)
    for _ in range(100_000):
        r.step()
    halted, steps, cells, head, state = m.run(100_000)
    assert not halted
    assert (steps, set(cells), head, state) == (r.steps, r.cells, r.head, r.state)
