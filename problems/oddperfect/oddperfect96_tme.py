#!/usr/bin/python3
"""No odd perfect number in 96 states: flag-free modulus, no divisor counter, five registers.

Program (registers n sm d r s; `hits`-free, the halt is the perfect number itself):

    n = 1; d = 0; sm = 0
    round:  while d ≠ 0:                       # d holds D at the test, D − 1 in the body: D = n−1 … 1
                r := n                         # copy_add via s
                M: while r ≠ 0:                # the loop's own decnz is one of the D units
                       d := s (restore)        # a no-op on the first iteration
                       while d ≠ 0: d −= 1; s += 1; if r == 0: leave M   # r < D: not a divisor
                                                                 else r −= 1
                   -- fell out: r == 0 exactly, D | n; here d = 0 and s = D − 1
                   d := s, sm += s; sm += 1                              # sm += D
                d := s (restore after an underflow exit; no-op after the exact one)
            F: while n ≠ 0: n −= 1; s += 1; if sm == 0: leave F         # sm < n: not perfect
                                                     else sm −= 1
               -- fell out: sm := sm − n, s = n
               E: if sm ≠ 0: leave E else halt                          # sm == n: perfect
            n += 1; sm := 0; s += n; n := s, d := s; n += 1              # n += 2, d = n − 1

Halts iff an odd n with σ(n) − n = n exists. Every odd n ≥ 1 is tested (n = 1: d = 0, no divisors,
sm = 0 ≠ 1). Compared with the verified 116: the underflow flag `fl` is gone (the failing `r.decnz`
is detected inline and `d` is restored from the copy scratch `s`, which holds exactly the units
taken), the divisor counter `c` is gone (`d` itself counts down from n − 1), the round-start resets of
`d` and `c` are gone, and `n` is rebuilt from the final subtraction's scratch instead of being
preserved by it. framework 52 + decision DAG 44.

    python oddperfect96_tme.py             # build machines/oddperfect96_tme.tm
    python oddperfect96_tme.py --check [N] # rigs: stride 1 from n = 1 halts at 6, from n = 7 at 28
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "sm", "d", "r", "s"]


class OddPerfect96(Program):
    stride = 2    # 2: the machine (odd n only). 1: the rig, every n, halts on 6 and 28
    start_n = 1

    @subroutine
    def main(self):
        n, sm, d, r, s = (self.reg(x) for x in REGS)
        S = self.seq_id
        # One D-unit of the subtraction: d -= 1; s += 1; then `if_not_decnz(r, X)` = [[r.decnz, break_fn], X]
        # runs X = leave M only when r was already 0.
        step = S(self.while_decnz(d, pairs(s.inc, self.if_not_decnz(r, "break_M"))))
        modloop = S(self.while_decnz(r, pairs(self.move_add(s, d), step)))
        divtest = self.lab("M", [modloop, pairs(self.move_add(s, d, sm), sm.inc)])
        # The label block is the car of a pair whose cdr is the restore loop (a sequence id).
        per_divisor = pairs(self.copy_add(n, r), [divtest, S(self.move_add(s, d))])
        fstep = S(self.while_decnz(n, pairs(s.inc, self.if_not_decnz(sm, "break_F"))))
        # The atom after F: `n.inc` for the machine (then d = n − 1 after the rebuild); `sm.inc` for
        # the stride-1 rig, where it is erased by `zero(sm)` so that d = n − 1 there too.
        lead = n.inc if self.stride == 2 else sm.inc
        final = pairs(self.lab("F", [fstep, self.lab("E", [[sm.decnz, "break_E"], "halt"])]), lead,
                      self.zero(sm), self.move_add(n, s), self.move_add(s, n, d), n.inc)
        round_body = pairs(self.while_decnz(d, per_divisor), final)
        return [*self.incs(n, self.start_n), self.lab("round", [round_body, "continue_round"])]


def build(stride: int = 2, start_n: int = 1) -> OddPerfect96:
    OddPerfect96.stride = stride
    OddPerfect96.start_n = start_n
    m = OddPerfect96()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "all6", "kw": {"stride": 1}, "expect_halt": True, "note": "every n from 1: halts on the perfect number 6"},
    {"tag": "all28", "kw": {"stride": 1, "start_n": 7}, "expect_halt": True, "note": "every n from 7: halts on the perfect number 28"},
]


def _run(kw: dict, budget: int):
    from bb import native
    from bb.tme import decode_regs, export

    m = build(**kw)
    path = os.path.join(ROOT, "scratch", "tme", f"oddperfect96_{'_'.join(f'{k}{v}' for k, v in kw.items()) or 'real'}.tm")
    export(m.tm, path)
    halted, steps, cells, _ = native.run(path, budget, timeout=3600)
    return halted, steps, decode_regs(cells, REGS) if halted else None


def trace(budget: int) -> bool:
    """At the rigged halts `s` holds the perfect number (n was drained into it), sm = 0 = n; and on the
    real machine the divisor sum at the end of each round equals sigma(n) - n for the first odd n."""
    from bb.nqltm import NqlMachine
    from bb.tme import decode_regs, export

    ok = True
    for kw, want in [({"stride": 1}, 6), ({"stride": 1, "start_n": 7}, 28)]:
        halted, steps, regs = _run(kw, budget)
        good = halted and regs["s"] == want and regs["n"] == 0 and regs["sm"] == 0
        ok &= good
        print(f"  halt registers {kw}: {regs} at {steps:,} (want s = {want}, n = sm = 0)  {'OK' if good else 'MISMATCH'}")
    m = build()
    path = os.path.join(ROOT, "scratch", "tme", "oddperfect96_trace.tm")
    export(m.tm, path)
    mm = NqlMachine.load(path)
    root, table = mm.names.index("main().0"), mm.table
    tape, head, q, last = {}, 0, 0, {}
    for _ in range(60_000_000):
        if q == root:
            v = decode_regs(tape, REGS)
            if v["d"] == 0 and v["r"] == 0 and v["s"] == 0:
                last[v["n"]] = v["sm"]
        row = table[q]
        w, dmove, nq = row[:3] if tape.get(head, 0) == 0 else row[3:]
        if w:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += dmove
        if nq == -1:
            break
        q = nq
    sums = {k: v for k, v in sorted(last.items()) if k % 2 == 1}
    sigma = {k: sum(x for x in range(1, k) if k % x == 0) for k in sums}
    good = len(sums) >= 5 and sums == sigma
    ok &= good
    print(f"  divisor sums at round end: {sums} (sigma(n) - n: {sigma})  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("oddperfect96", build, HERE, RIGS, budget=30_000_000_000, trace=trace)
