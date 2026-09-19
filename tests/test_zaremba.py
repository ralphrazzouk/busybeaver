"""Finite arithmetic and blank-tape regressions, not a proof of Zaremba's conjecture."""

import importlib.util
from math import gcd
from pathlib import Path
import sys

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT

HERE = Path(ROOT) / "problems" / "zaremba"


def load(name):
    spec = importlib.util.spec_from_file_location(f"_zaremba_{name}", HERE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


ref = load("reference")
hand = load("hand_zaremba")
packing = load("packing")


class Run:
    def __init__(self, cap=5, state="Boot", cells=(), head=0):
        self.table, self.unused = hand.transition_table(cap)
        self.packed, self.aliases = hand.packed_table(cap)
        self.packed_state = self.aliases[state]
        self.state = state
        self.cells = set(cells)
        self.head = head
        self.steps = 0

    def step(self):
        symbol = int(self.head in self.cells)
        assert (self.state, symbol) not in self.unused, (self.state, symbol, self.head, self.steps)
        raw_write, raw_direction, target = self.table[self.state][symbol]
        write, direction, packed_target = self.packed[self.packed_state][symbol]
        assert (write, direction, packed_target) == (raw_write, raw_direction, None if target is None else self.aliases[target])
        self.packed_state = packed_target
        if write:
            self.cells.add(self.head)
        else:
            self.cells.discard(self.head)
        self.head += 1 if direction == "R" else -1
        self.state = target
        self.steps += 1

    def until(self, predicate, budget=2_000_000):
        limit = self.steps + budget
        while not predicate(self):
            assert self.state is not None, (self.steps, self.cells)
            assert self.steps < limit, (self.state, self.head, self.steps)
            self.step()
        return self

    def blocks(self):
        blocks = []
        for p in sorted(self.cells):
            if blocks and p == blocks[-1][-1] + 1:
                blocks[-1].append(p)
            else:
                blocks.append([p])
        return blocks


def seeded_pair(d, b, cap, offset=0, padding=1):
    a = d - b
    q = d + 2
    x = q + cap + padding
    y = x + a + 1
    cells = set(range(a)) | set(range(a + 1, d + 1)) | set(range(q, q + cap)) | set(range(x, x + a)) | set(range(y, y + b))
    return Run(cap, "EnterL", {p + offset for p in cells}, x + offset)


@pytest.mark.parametrize("cap", range(1, 7))
def test_reference_matches_both_expansions(cap):
    for d in range(2, 151):
        for b in range(1, d):
            qs, alternative = ref.cf_expansions(b, d)
            expected = gcd(d, b) == 1 and (max(qs) <= cap or max(alternative) <= cap)
            assert ref.euclid_ok(d, b, cap) == expected
            assert ref.cf_ok(d, b, cap) == expected


def test_final_quotient_and_coprimality():
    assert ref.cf_expansions(1, 6) == ([6], [5, 1])
    assert ref.euclid_ok(6, 1, 5)
    assert not ref.euclid_ok(7, 1, 5)
    assert not ref.euclid_ok(13, 2, 5)  # nonfinal 6 cannot be split
    assert ref.cf_quotients(2, 12) == [6]
    assert not ref.euclid_ok(12, 2, 5)  # acceptable quotients are not enough


@pytest.mark.parametrize("d,b,cap,error", [(1, 1, 5, ValueError), (2, 0, 5, ValueError), (2, -1, 5, ValueError), (2, 2, 5, ValueError), (2, 3, 5, ValueError), (2, 1, 0, ValueError), (2, 1, -1, ValueError), (2.0, 1, 5, TypeError), (2, True, 5, TypeError), (2, 1, False, TypeError)])
def test_invalid_reference_inputs(d, b, cap, error):
    with pytest.raises(error):
        ref.euclid_ok(d, b, cap)
    with pytest.raises(error):
        ref.cf_ok(d, b, cap)


@pytest.mark.parametrize("cap,want", [(1, 4), (2, 6), (3, 6), (4, 54)])
def test_reference_first_failures(cap, want):
    assert ref.first_failure(cap, 160) == want
    assert ref.first_failure(cap, want - 1) is None


@pytest.mark.parametrize("cap", range(1, 7))
def test_every_small_pair_on_actual_transition_table(cap):
    for d in range(2, 41):
        for b in range(1, d):
            run = seeded_pair(d, b, cap)
            original = {p for p in run.cells if p <= d}
            run.until(lambda r: r.state in {"SuccessErase", "FailAtQ", "FailToEnd"})
            assert (run.state == "SuccessErase") == ref.euclid_ok(d, b, cap), (d, b, cap, run.state)
            assert {p for p in run.cells if p <= d} == original


@pytest.mark.parametrize("offset,padding", [(-113, 1), (37, 17), (-9, 41)])
def test_arithmetic_has_no_absolute_origin_or_gap_assumption(offset, padding):
    for d, b in [(6, 1), (7, 1), (13, 2), (55, 34), (54, 25), (150, 71), (144, 89), (12, 2)]:
        run = seeded_pair(d, b, 5, offset, padding)
        run.until(lambda r: r.state in {"SuccessErase", "FailAtQ", "FailToEnd"})
        assert (run.state == "SuccessErase") == ref.euclid_ok(d, b, 5)


def expected_pairs(cap, last_d):
    out = []
    for d in range(2, last_d + 1):
        for b in range(1, d):
            out.append((d, b))
            if ref.euclid_ok(d, b, cap):
                break
        else:
            break
    return out


@pytest.mark.parametrize("cap,last_d", [(1, 4), (2, 6), (3, 6), (4, 54), (5, 80)])
def test_blank_candidate_enumeration_and_copy(cap, last_d):
    expected = expected_pairs(cap, last_d)
    run = Run(cap)
    seen = []
    for d, b in expected:
        run.until(lambda r: r.state == "InitBackA" and r.head not in r.cells)
        blocks = run.blocks()
        assert [len(block) for block in blocks] == [d - b, b] + ([cap - 1] if cap > 1 else [])
        assert d + 2 not in run.cells  # the copy-completion marker, restored before arithmetic
        assert blocks[0][0] == 0
        seen.append((sum(map(len, blocks[:2])), len(blocks[1])))
        run.step()
        run.until(lambda r: r.state == "Lmark")
        assert [len(block) for block in run.blocks()] == [d - b, b, cap, d - b, b]
        assert run.head == run.blocks()[-1][0]
        run.step()
    assert seen == expected
    if cap <= 4:
        run.until(lambda r: r.state is None)
        assert run.cells == set(range(1, last_d + 1))
        assert run.head == 0


def test_exact_generation_and_binary_shape(tmp_path):
    machine = hand.build()
    stored = HERE / "machines" / "zaremba_hand.tm"
    assert machine == NqlMachine.load(str(stored))
    assert machine.states == 76
    assert hand.build(compact=False).states == 87
    assert machine.names[0] == "Boot"
    text = hand.machine_text(machine)
    assert stored.read_text(encoding="utf-8") == text
    out = tmp_path / "generated.tm"
    out.write_text(text, encoding="utf-8")
    assert NqlMachine.load(str(out)) == machine
    assert [(machine.names[q], s) for q, row in enumerate(machine.table) for s in (0, 1) if row[3 * s + 2] == -1] == [("NextCheck", 0)]


@pytest.mark.parametrize("cap", range(1, 6))
def test_independent_continuant_denominator_search(cap):
    # Enumerate bounded CF words directly, including words ending in 1; no Euclid test is used here.
    denominators = set()
    pending = [(0, 1)]
    while pending:
        previous, current = pending.pop()
        for quotient in range(1, cap + 1):
            denominator = quotient * current + previous
            if denominator <= 160:
                denominators.add(denominator)
                pending.append((current, denominator))
    assert {d for d in range(2, 161) if ref.witness(d, cap) is not None} == denominators - {1}


@pytest.mark.parametrize("side", ["L", "R"])
def test_single_division_phase_for_all_small_blocks_and_quotas(side):
    cap = 5
    for x in range(1, 25):
        for y in range(1, 25):
            for quota in range(1, cap + 1):
                q_start, x_start = 5, 12
                y_start = x_start + x + 1
                cells = {0, 2} | set(range(q_start, q_start + quota)) | set(range(x_start, x_start + x)) | set(range(y_start, y_start + y))
                run = Run(cap, f"Enter{side}", cells, x_start)
                run.until(lambda r: r.state in {f"{side}split", "FailAtQ"})
                dividend, divisor = (x, y) if side == "L" else (y, x)
                full_sweeps = (dividend - 1) // divisor
                assert (run.state == "FailAtQ") == (full_sweeps >= quota)
                assert {p for p in run.cells if p < q_start} == {0, 2}
                if full_sweeps < quota:
                    r = (dividend - 1) % divisor + 1
                    expected = [r, y - r] if side == "L" else [x - r, r]
                    actual = [len(block) for block in run.blocks() if block[0] >= x_start]
                    assert actual == [n for n in expected if n]
                    assert sum(q_start <= p < q_start + cap for p in run.cells) == quota - full_sweeps


@pytest.mark.parametrize("cap,states", [(1, 75), (2, 75), (3, 75), (4, 75), (5, 76)])
def test_packing_certificate_and_rig_artifacts(cap, states):
    original, unused = hand.transition_table(cap)
    packed, aliases = hand.packed_table(cap)
    # Verify all defined edges, not just edges encountered in the finite tests.
    packing.check_certificate(original, unused, packed, aliases)
    assert len(packed) == states
    assert aliases["Boot"] == next(iter(packed))
    path = HERE / "machines" / ("zaremba_hand.tm" if cap == 5 else f"zaremba_hand_cap{cap}.tm")
    assert NqlMachine.load(str(path)) == hand.build(cap)
    assert path.read_text(encoding="utf-8") == hand.machine_text(hand.build(cap))


@pytest.mark.parametrize("cap", range(1, 7))
def test_shared_copy_for_all_small_source_blocks(cap):
    offset = -19
    for a in range(1, 17):
        for b in range(1, 17):
            d = a + b
            q = d + 2
            x = q + cap + 1
            y = x + a + 1
            source = set(range(a)) | set(range(a + 1, d + 1))
            ready = source | set(range(q + 1, q + cap))
            run = Run(cap, "InitBackA", {p + offset for p in ready}, offset - 1)
            run.until(lambda r: r.state == "Lmark")
            expected = source | set(range(q, q + cap)) | set(range(x, x + a)) | set(range(y, y + b))
            assert run.cells == {p + offset for p in expected}
            assert run.head == y + offset


@pytest.mark.parametrize("kind", ["success", "gcd_failure", "quota_failure"])
@pytest.mark.parametrize("padding", [1, 2, 19])
def test_counted_cleanup_preserves_input_for_one_or_two_work_blocks(kind, padding):
    for a in range(1, 7):
        for b in range(1, 7):
            for quota in ((1,) if kind == "quota_failure" else (1, 3, 5)):
                d, cap = a + b, 5
                q = d + 2
                x = q + cap + padding
                source = set(range(a)) | set(range(a + 1, d + 1))
                cells = source | set(range(q, q + quota))
                if kind == "quota_failure":
                    cells |= set(range(x, x + a)) | set(range(x + a + 1, x + a + b + 1))
                    state, head = "FailAtQ", q
                elif kind == "gcd_failure":
                    cells |= set(range(x, x + a + b))
                    state, head = "FailToEnd", x
                else:
                    cells.add(x)
                    state, head = "SuccessErase", x
                run = Run(cap, state, cells, head)
                run.until(lambda r: r.state in {"PrepareA", None})
                if kind == "success":
                    assert run.state == "PrepareA"
                    assert run.cells == set(range(d)) | {d + 1}
                elif a == 1:
                    assert run.state is None and run.head == 0
                    assert run.cells == set(range(1, d + 1))
                else:
                    assert run.state == "PrepareA"
                    assert run.cells == set(range(a - 1)) | set(range(a, d + 1))


@pytest.mark.parametrize("cap,states", [(1, 78), (2, 80), (3, 82), (4, 84), (5, 86)])
def test_archived_86_state_builder_and_artifacts_are_preserved(cap, states):
    previous = load("hand_zaremba86")
    machine = previous.build(cap)
    filename = "zaremba_hand86.tm" if cap == 5 else f"zaremba_hand86_cap{cap}.tm"
    stored = HERE / "machines" / filename
    assert machine.states == states
    assert previous.build(cap, compact=False).states == 84 + 3 * cap
    assert machine == NqlMachine.load(str(stored))
    assert stored.read_text(encoding="utf-8") == previous.machine_text(machine)
    original, unused = previous.transition_table(cap)
    packed, aliases = previous.packed_table(cap)
    packing.check_certificate(original, unused, packed, aliases)


def test_archived_102_state_builder_and_artifact_are_preserved():
    previous = load("hand_zaremba102")
    machine = previous.build()
    assert machine.states == 102
    assert machine == NqlMachine.load(str(HERE / "machines" / "zaremba_hand102.tm"))


@pytest.mark.parametrize("cap", range(1, 7))
@pytest.mark.parametrize("side", ["L", "R"])
def test_shared_reset_restores_quota_source_and_phase_marker(cap, side):
    offset = -37
    next_side = "R" if side == "L" else "L"
    for a, b in [(1, 1), (2, 5), (7, 3)]:
        d = a + b
        q = d + 2
        source = set(range(a)) | set(range(a + 1, d + 1))
        for quota in range(1, cap + 1):
            for padding in (1, 2, 19):
                for x in range(1, 9):
                    for y in range(1, 9):
                        x_start = q + cap + padding
                        y_start = x_start + x + 1
                        work = set(range(x_start, x_start + x)) | set(range(y_start, y_start + y))
                        cells = source | set(range(q, q + quota)) | work
                        head = y_start if side == "L" else x_start + x - 1
                        run = Run(cap, f"{side}split", {p + offset for p in cells}, head + offset)
                        run.until(lambda r: r.state == "InitQ0")
                        marked_work = work - ({y_start} if side == "L" else set())
                        assert run.cells == {p + offset for p in source | {q - 1} | marked_work}
                        assert run.head == q + offset
                        run.until(lambda r: r.state == "InitBackMarked")
                        ready = source | {q - 1} | set(range(q + 1, q + cap)) | marked_work
                        assert run.cells == {p + offset for p in ready}
                        assert run.head == q - 1 + offset
                        run.until(lambda r: r.state == f"{next_side}mark")
                        expected = source | set(range(q, q + cap)) | work
                        assert run.cells == {p + offset for p in expected}
                        assert run.head == (y_start if next_side == "L" else x_start + x - 1) + offset


def test_omitted_reads_have_exact_documented_domains():
    for cap in range(1, 7):
        _, unused = hand.transition_table(cap)
        zero_only = {"Boot", "BootGap", "BootB", "InitTurn", "LterminalSep", "RterminalSep", "ResetRSeparator"}
        zero_only |= {f"InitQ{i}" for i in range(cap)}
        one_only = {"Lerase", "Rerase", "LterminalOne", "RterminalOne", "FullLEraseQ", "FullREraseQ", "FailAtQ", "NextEraseA", "SuccessSeparate"}
        assert unused == {(s, 1) for s in zero_only} | {(s, 0) for s in one_only}


@pytest.mark.parametrize("cap", [0, -1, 1.5, True])
def test_invalid_builder_cap(cap):
    with pytest.raises((TypeError, ValueError)):
        hand.build(cap)


@pytest.fixture(scope="module")
def native():
    from bb import native

    if native.native_path() is None:
        pytest.skip("native simulator unavailable; long checks must not silently fall back to Python")
    return native


@pytest.mark.parametrize("cap,d,steps", [(1, 4, 680), (2, 6, 2338), (3, 6, 2270), (4, 54, 2_199_042)])
def test_native_genuine_blank_halts(native, cap, d, steps):
    path = HERE / "machines" / f"zaremba_hand_cap{cap}.tm"
    result = native.run(str(path), 3_000_000, timeout=30)
    assert result == (True, steps, {p: 1 for p in range(1, d + 1)}, 0)
    assert NqlMachine.load(str(path)).run_fast(3_000_000) == result


@pytest.mark.parametrize("cap,d,steps", [(1, 4, 668), (2, 6, 2306), (3, 6, 2240), (4, 54, 2_196_020)])
def test_native_archived_86_genuine_blank_halts(native, cap, d, steps):
    path = HERE / "machines" / f"zaremba_hand86_cap{cap}.tm"
    assert native.run(str(path), 3_000_000, timeout=30) == (True, steps, {p: 1 for p in range(1, d + 1)}, 0)


def test_native_real_machine_and_python_agreement(native):
    path = HERE / "machines" / "zaremba_hand.tm"
    assert native.run(str(path), 1_000_000, timeout=30) == hand.build().run_fast(1_000_000)
    halted, steps, cells, head = native.run(str(path), 200_000_000, timeout=30)
    assert not halted and steps == 200_000_000
    assert cells and isinstance(head, int)
