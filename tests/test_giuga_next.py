"""Regressions for the 82-state Giuga table: the verified 83 with `g9`/`g1` identified and a new boot.

The 82 has its own Lean proof (lean/BBRank/Giuga82). Its finite evidence is that, after its boot, it runs in lockstep with the 83 under the renaming g1 -> g9, plus the diagnostic halting variants and a long native nonhalt run.
"""
import importlib.util
import os
import subprocess
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem

DIRECTORY = Path(ROOT) / "problems" / "giuga"
PATH82 = DIRECTORY / "machines" / "giuga_next82.tm"
PATH83 = DIRECTORY / "machines" / "giuga_hand.tm"
SPEC = importlib.util.spec_from_file_location("_giuga_next", DIRECTORY / "hand_giuga_next.py")
BUILDER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BUILDER)
REN = {"g1": "g9"}


def trace(m, steps):
    st, tape, pos, out = 0, {}, 0, []
    for _ in range(steps):
        s = tape.get(pos, 0)
        w, d, t = m.table[st][3 * s:3 * s + 3]
        out.append((m.names[st], frozenset(p - pos for p, v in tape.items() if v)))
        tape[pos] = w
        pos += d
        st = t
        if st == -1:
            out.append(("HALT", frozenset(p - pos for p, v in tape.items() if v)))
            break
    return out


def test_generator_reproduces_82_and_it_is_the_83_renamed():
    m82, m83 = NqlMachine.load(str(PATH82)), NqlMachine.load(str(PATH83))
    assert BUILDER.build() == m82
    assert m82.states == 82 and set(m83.names) - set(m82.names) == {"g1"}
    rows83 = dict(zip(m83.names, m83.table))
    idx = {n: i for i, n in enumerate(m82.names)}
    ren = lambda t: -1 if t == -1 else idx[REN.get(m83.names[t], m83.names[t])]
    for name, row in zip(m82.names, m82.table):
        src = rows83[name]
        expected0 = (src[0], src[1], ren(src[2]))
        expected1 = (src[3], src[4], ren(src[5]))
        if name == "g9":
            g1 = rows83["g1"]
            expected1 = (g1[3], g1[4], ren(g1[5]))
        if name == "g0":
            expected0 = (1, 1, idx["REJ_ERASE"])      # the new boot row
        assert row[:3] == expected0, name
        assert row[3:] == expected1, name
    assert [(n, s) for n, r in zip(m82.names, m82.table) for s, t in enumerate((r[2], r[5])) if t == -1] == [("DIV_ZERO", 0)]


def test_boot_joins_the_verified_run_and_stays_in_lockstep():
    a = trace(NqlMachine.load(str(PATH82)), 300_000)
    b = trace(NqlMachine.load(str(PATH83)), 300_000)
    b_index = {(REN.get(q, q), c): i for i, (q, c) in enumerate(b)}
    join = next(i for i, cfg in enumerate(a) if i > 0 and cfg in b_index)
    j = b_index[a[join]]
    assert join <= 8
    for k in range(len(a) - join):
        assert a[join + k] == (REN.get(b[j + k][0], b[j + k][0]), b[j + k][1])


@pytest.mark.parametrize("kwargs,witness,steps", [({"require_composite": False}, 2, 138), ({"korselt": False}, 30, 362_864)])
def test_diagnostic_variants_halt_with_decoded_witness(kwargs, witness, steps):
    m = BUILDER.build(**kwargs)
    assert m.states == 82
    st, tape, pos, n = 0, {}, 0, 0
    while st != -1:
        s = tape.get(pos, 0)
        w, d, t = m.table[st][3 * s:3 * s + 3]
        tape[pos] = w
        pos += d
        st = t
        n += 1
        assert n <= steps
    assert n == steps
    ring = pos - 2
    left = ring - 2
    while tape.get(left):
        left -= 1
    assert ring - 2 - left == witness


def test_metadata_registers_82_as_verified_next_to_the_83():
    problem = load_problem("giuga")
    by_id = {p.id: p for p in problem.placements}
    assert by_id["hand-83"].status == "verified" and by_id["hand-82"].status == "verified"
    assert by_id["hand-82"].machine == "machines/giuga_next82.tm"
    assert problem.best().id == "hand-82" and problem.best_verified().id == "hand-82"


NATIVE = Path(ROOT) / "tools" / "tmrun" / ("tmrun.exe" if os.name == "nt" else "tmrun")


@pytest.mark.skipif(not NATIVE.is_file(), reason="no prebuilt native simulator")
def test_native_agrees_on_a_prefix():
    m = NqlMachine.load(str(PATH82))
    out = subprocess.run([str(NATIVE), str(PATH82), "200000"], check=True, capture_output=True, text=True, timeout=30)
    fields = dict(line.split(" ", 1) for line in out.stdout.splitlines())
    origin, bits = fields["tape"].split(" ", 1)
    cells = {int(origin) + i for i, bit in enumerate(bits) if bit == "1"}
    halted, steps, expected, head, _ = m.run(200_000)
    assert (fields["halted"] == "1", int(fields["steps"]), cells, int(fields["head"])) == (halted, steps, set(expected), head)
