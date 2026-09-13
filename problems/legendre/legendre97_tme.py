#!/usr/bin/python3
"""Legendre's conjecture in 97 states: flag-free trial division, no counters beyond the candidate count.

Registers cnt w d r s t. The round for n starts with t = n² − 1 and cnt = 2n − 2 + (remaining) …
precisely: at the round head t = n² − 1, cnt = 2n, w = d = r = s = 0.

    round:  t += 1                                  # t = n²
            C: while cnt ≠ 0:                       # candidates P = n²+1 … n²+2n; fall-out: no prime -> halt
                   w += 1; r := t, d := t (move); r += 1          # P = r = t + 1, first divisor D = P − 1 = d
                   D: while d ≠ 0:                                # the body sees d = D − 1
                          r := t (move; t = 0 afterwards)         # a no-op for the first divisor
                          M: while r ≠ 0:                         # the loop's decnz is one of the D units
                                 t += 1; d := s (restore)         # d + s = D − 1 from here on
                                 while d ≠ 0: d −= 1; s += 1; if r == 0 leave M; r −= 1; t += 1
                             -- exact: D ∣ P, t = P, d = 0, s = D − 1
                             if s ≠ 0: s := 0; leave D            # D ≥ 2: composite, next candidate
                             (s = 0: D = 1, P is prime; `while d` with d = 0 falls out)
                          d := s (restore after an underflow exit: r < D)
                      -- fell out of `while d`: only D = 1 divided P, P is prime
                      leave C
            t += cnt, w += cnt (the untested candidates are skipped); cnt := w (= 2n); cnt += 2

Halts iff some interval (n², (n+1)²) contains no prime. The round is entered at its tail: on the
all-zero register file the moves are no-ops and `cnt += 2` is the boot for n = 1. framework 54 +
decision DAG 43. Compared with the verified 129: no primality flag `fnd` (a prime *leaves* the
candidate loop), no underflow flag `fl`, no divisor counter `c` (`d` counts itself down from P − 1),
no `n` and `p` registers (`t` walks the squares and `w` counts the interval), and every remaining
`zero` is gone.

    python legendre97_tme.py             # build machines/legendre97_tme.tm
    python legendre97_tme.py --check [N] # rigs: K candidates per interval halt at t = 4, 9, 16, 35
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["cnt", "w", "d", "r", "s", "t"]


class Legendre97(Program):
    fixed_cnt = None    # None: the machine (cnt := 2n + 2). K: the rig, K candidates after every t

    @subroutine
    def main(self):
        cnt, w, d, r, s, t = (self.reg(x) for x in REGS)
        S = self.seq_id
        step = S(self.while_decnz(d, pairs(s.inc, self.if_not_decnz(r, "break_M"), t.inc)))
        modloop = S(self.while_decnz(r, pairs(t.inc, self.move_add(s, d), step)))
        verdict = [s.decnz, pairs(self.zero(s), "break_D")]
        divtest = self.lab("M", [modloop, verdict])
        per_divisor = pairs(self.move_add(t, r), [divtest, S(self.move_add(s, d))])
        divloop = self.lab("D", [S(self.while_decnz(d, per_divisor)), "break_C"])
        cand = pairs(w.inc, self.move_add(t, r, d), [r.inc, divloop])
        cloop = self.lab("C", [S(self.while_decnz(cnt, cand)), "halt"])
        if self.fixed_cnt is None:
            body = pairs(self.move_add(cnt, t, w), self.move_add(w, cnt), cnt.inc, cnt.inc, t.inc, cloop)
        else:
            body = pairs(self.move_add(cnt, t, w), self.zero(w), *([cnt.inc] * self.fixed_cnt), t.inc, cloop)
        return [self.lab("round", [body, "continue_round"])]


def build(fixed_cnt: int | None = None) -> Legendre97:
    Legendre97.fixed_cnt = fixed_cnt
    m = Legendre97()
    m.build_machine()
    return m


def reference(K: int) -> int:
    """The rig: intervals of K candidates after t = 1, 1 + K + 1, …; the halt's t is the last candidate
    of the first interval without a prime."""
    def prime(p):
        return p >= 2 and all(p % q for q in range(2, p))
    t = 1
    while True:
        if not any(prime(t + i) for i in range(1, K + 1)):
            return t + K
        t += K + 1


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "K1", "kw": {"fixed_cnt": 1}, "expect_halt": True, "note": "one candidate per interval: 2 is prime, 4 is not; halt at t = 4"},
    {"tag": "K2", "kw": {"fixed_cnt": 2}, "expect_halt": True, "note": "two candidates: {2,3} {5,6} {8,9}; halt at t = 9"},
    {"tag": "K3", "kw": {"fixed_cnt": 3}, "expect_halt": True, "note": "three candidates: … {14,15,16}; halt at t = 16"},
    {"tag": "K4", "kw": {"fixed_cnt": 4}, "expect_halt": True, "note": "four candidates: … {32,33,34,35}; halt at t = 35"},
]


def _run(kw: dict, budget: int):
    from bb import native
    from bb.tme import decode_regs, export

    m = build(**kw)
    path = os.path.join(ROOT, "scratch", "tme", f"legendre97_{'_'.join(f'{k}{v}' for k, v in kw.items()) or 'real'}.tm")
    export(m.tm, path)
    halted, steps, cells, _ = native.run(path, budget, timeout=3600)
    return halted, steps, decode_regs(cells, REGS) if halted else None


def trace(budget: int) -> bool:
    """At the rigged halts t is the last candidate of the first prime-free interval, cnt = 0 and the
    scratch registers are clear; on the real machine the round heads show t = n² − 1, cnt = 2n."""
    from bb.nqltm import NqlMachine
    from bb.tme import decode_regs, export

    ok = True
    for K in (1, 2, 3, 4):
        halted, steps, regs = _run({"fixed_cnt": K}, budget)
        want = reference(K)
        good = halted and regs["t"] == want and regs["cnt"] == 0 and regs["d"] == regs["r"] == regs["s"] == 0
        ok &= good
        print(f"  halt registers [K={K}]: {regs} at {steps:,} (want t = {want})  {'OK' if good else 'MISMATCH'}")
    m = build()
    path = os.path.join(ROOT, "scratch", "tme", "legendre97_trace.tm")
    export(m.tm, path)
    mm = NqlMachine.load(path)
    root, table = mm.names.index("main().0"), mm.table
    tape, head, q, heads = {}, 0, 0, {}
    for _ in range(40_000_000):
        if q == root:
            v = decode_regs(tape, REGS)
            if v["d"] == v["r"] == v["s"] == v["w"] == 0 and v["cnt"] % 2 == 0 and v["cnt"] >= 2 and v["cnt"] not in heads:
                heads[v["cnt"]] = v["t"]
        row = table[q]
        wr, mv, nq = row[:3] if tape.get(head, 0) == 0 else row[3:]
        if wr:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += mv
        if nq == -1:
            break
        q = nq
    want = {c: (c // 2) ** 2 - 1 for c in heads}
    good = len(heads) >= 4 and heads == want
    ok &= good
    print(f"  round heads cnt -> t: {heads} (want (cnt/2)² − 1: {want})  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("legendre97", build, HERE, RIGS, budget=30_000_000_000, trace=trace)
