#!/usr/bin/python3
"""Brocard's problem compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    n = 1; f = 1; k = 7                      # k: rounds still to skip (n = 1..7 are not tested)
    round:  if k > 0: k -= 1                 # skip the test for n ≤ 7 (4, 5, 7 are the known solutions)
            else:  r := f + 1; w := 1
                   loop:  r −= w  (if r < w: not a square, leave)
                          if r == 0: halt    (f + 1 is a square: a counterexample)
                          w += 2
            n += 1; f *= n

Halts iff some n ≥ 8 has n! + 1 a perfect square. Registers: n f k r w fl s s2.

    python brocard_tme.py                # build
    python brocard_tme.py --check [N]    # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "f", "k", "r", "w", "fl", "s", "s2"]


class Brocard(Program):
    skip = 7   # rounds skipped before testing; 7 is the real machine (test from n = 8)

    @subroutine
    def mul_into(self, f, n):
        """f *= n, using scratch s2 for the moved copy of f (copy_add uses s)."""
        s2 = self.reg("s2")
        return [
            self.while_decnz(f, s2.inc),
            self.while_decnz(s2, self.copy_add(n, f)),
        ]

    @subroutine
    def main(self):
        n, f, k, r, w, fl = (self.reg(x) for x in REGS[:6])

        # square test: r := f + 1, subtract odd numbers; r == 0 → halt; r < w → leave
        wl = self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, w, fl),
            self.lab("fl", [[fl.decnz, pairs(self.zero(fl), "break_T")], w.inc]), w.inc)))
        test = self.lab("T", [wl, "halt"])          # fell out of the while: r reached 0 exactly

        # test the current (n, f) first, then advance: the label gets `n.inc` as its atom neighbour
        round_body = pairs(
            self.lab("sk", [
                [k.decnz, "break_sk"],              # still skipping (n ≤ 7)
                pairs(self.zero(r), self.copy_add(f, r), r.inc, self.zero(w), w.inc, test),
            ]),
            n.inc,
            self.mul_into(f, n),
        )
        return [n.inc, f.inc, *self.incs(k, self.skip), self.lab("round", [round_body, "continue_round"])]


def build(skip: int = 7) -> Brocard:
    Brocard.skip = skip
    m = Brocard()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "skip3", "kw": {"skip": 3}, "expect_halt": True, "note": "tests from n = 4: halts on 4! + 1 = 25"},
    {"tag": "skip4", "kw": {"skip": 4}, "expect_halt": True, "note": "tests from n = 5: halts on 5! + 1 = 121"},
    # (testing from n = 6 would halt on 7! + 1 = 71², but reaching 7! costs > 3·10⁹ steps on this
    # machine, the register trace in the design notes shows f = 720 and the 721 test proceeding.)
]

if __name__ == "__main__":
    cli("brocard", build, HERE, RIGS, budget=300_000_000)
