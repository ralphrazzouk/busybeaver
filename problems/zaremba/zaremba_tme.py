#!/usr/bin/python3
"""Zaremba's conjecture (bound 5) as a TMBuilder register program.

For every d ≥ 2 some b in 1..d−1 has gcd(b, d) = 1 and a continued fraction b/d = [0; q1, …, qn] with all qi ≤ 5, where the last quotient may also be 6 (= 5, 1). Registers d b c x y k s.

    d = 2
    round:  b := 1; c := d − 1                       # c counts the remaining b
            B: x := d, y := b (copies)
               E: k := 6
                  Q: S: while y ≠ 0: y −= 1; s += 1; if x == 0 leave S (underflow); x −= 1
                     -- complete subtraction: y := s; if k == 0 fail (seventh subtraction); k −= 1; continue Q
                  -- underflow: s = remainder + 1; x += s, y += s (y restored); x −= 1
                  if x ≠ 0: if k == 0 fail (quotient 6 with a remainder); swap x, y; continue E
                  if y == 1 success; else fail (common factor y)
               fail: x := y := 0; b += 1; if c == 0 HALT; c −= 1; continue B
            success: d += 1

Halts iff some d ≥ 2 has no such b. Rigs replace the cap 5 by C: C = 1, 2, 3, 4 halt at the first d whose every coprime b has a partial quotient > C in every expansion: d = 4, 6, 6, 54 (reference.py).

    python zaremba_tme.py             # build machines/zaremba_tme.tm
    python zaremba_tme.py --check [N] # rigs
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["d", "b", "c", "x", "y", "k", "s"]


class Zaremba(Program):
    cap = 5   # the bound; rigs lower it

    @subroutine
    def main(self):
        d, b, c, x, y, k, s = (self.reg(r) for r in REGS)
        S = self.seq_id
        fail = pairs(self.zero(x), self.zero(y), b.inc, [c.decnz, "continue_B"], "halt")
        sub = S(self.while_decnz(y, pairs(s.inc, self.if_not_decnz(x, "break_Q"))))
        qloop = self.lab("Q", [sub, pairs(self.move_add(s, y), [k.decnz, "continue_Q"], fail)])
        swap = pairs(self.move_add(x, s), self.move_add(y, x), self.move_add(s, y))
        after = pairs(self.move_add(s, x, y), x.decnz,
                      [x.decnz, pairs(x.inc, [k.decnz, pairs(swap, "continue_E")], fail)],
                      [y.decnz, [[y.decnz, fail], "break_B"]])
        estep = pairs(self.zero(k), *[k.inc] * (self.cap + 1), [qloop, after], "continue_E")
        eloop = self.lab("E", estep)
        bbody = pairs(self.copy_add(d, x), self.copy_add(b, y), eloop, "continue_B")
        bloop = self.lab("B", bbody)
        round_body = pairs(self.zero(b), b.inc, self.zero(c), self.copy_add(d, c), c.decnz, bloop, d.inc)
        return [d.inc, d.inc, self.lab("round", [round_body, "continue_round"])]


def build(cap=5) -> Zaremba:
    Zaremba.cap = cap
    m = Zaremba()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "cap1", "kw": {"cap": 1}, "expect_halt": True, "note": "bound 1 fails at d = 4"},
    {"tag": "cap2", "kw": {"cap": 2}, "expect_halt": True, "note": "bound 2 fails at d = 6"},
    {"tag": "cap3", "kw": {"cap": 3}, "expect_halt": True, "note": "bound 3 fails at d = 6"},
    {"tag": "cap4", "kw": {"cap": 4}, "expect_halt": True, "note": "bound 4 fails at d = 54: halts after 1.45·10¹¹ steps (run with --check 150000000000)"},
]


def trace(budget: int) -> bool:
    from bb.tme import decode_regs, run_variant

    ok = True
    for cap, want in ((1, 4), (2, 6), (3, 6), (4, 54)):
        _, halted, steps, cells, _ = run_variant(build, f"zaremba_cap{cap}", budget, cap=cap)
        regs = decode_regs(cells, REGS)
        good = halted and regs["d"] == want
        ok &= good
        print(f"  halt registers [cap{cap}]: {regs} after {steps:,} steps (want d = {want})  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("zaremba", build, HERE, RIGS, budget=2_000_000_000, trace=trace)
