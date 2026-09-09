#!/usr/bin/python3
"""No odd perfect number, compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    n = 1
    round:  sm := 0; d := 1; c := n − 1                 # c: divisors still to try
            while c ≠ 0:
                r := n
                loop: r −= d  (if r < d: leave)          # r := n mod d
                if r == 0: sm += d                       # d divides n
                d += 1
            if sm == n: halt                             # perfect
            n += 2                                      # next odd candidate

Halts iff an odd perfect number exists. Registers: n sm d c r fl s (+ the flag machinery).
Rigged variants compare sm with a constant instead of n.

    python oddperfect_tme.py             # build
    python oddperfect_tme.py --check [N] # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "sm", "d", "c", "r", "fl", "s"]


class OddPerfect(Program):
    target_const = None   # None: halt iff sm == n; an int: halt iff sm == that constant (rigs)

    @subroutine
    def main(self):
        n, sm, d, c, r, fl = (self.reg(x) for x in REGS[:6])

        # r := n mod d by repeated subtraction; then if r == 0: sm += d
        modloop = self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, d, fl),
            self.lab("fl", [[fl.decnz, pairs(self.zero(fl), "break_M")], d.inc]), d.decnz)))
        # fell out of the while: r reached 0 exactly → d | n
        divtest = self.lab("M", [modloop, self.seq_id(self.copy_add(d, sm))])

        per_divisor = pairs(
            self.zero(r), self.copy_add(n, r),
            divtest,
            d.inc,
        )

        # sm == n ? subtract n from sm: underflow → sm < n; leftover → sm > n; exactly 0 → halt.
        # (Rigged variants subtract a constant instead of n.)
        subtract = self.sub_flag(sm, n, fl) if self.target_const is None else self.dec_by_flag(sm, self.target_const, fl)
        final = pairs(
            subtract,
            self.lab("F", [[fl.decnz, pairs(self.zero(fl), "break_F")],
                           self.lab("E", [[sm.decnz, pairs(self.zero(sm), "break_E")], "halt"])]),
            n.inc,   # atom neighbour for the label; with the inc below, n += 2 per round
        )

        # tests n = 1 (harmless), 3, 5, …
        round_body = pairs(
            self.zero(sm), self.zero(d), d.inc,
            self.zero(c), self.copy_add(n, c), c.decnz,
            self.while_decnz(c, per_divisor),
            final,
            n.inc,
        )
        return [n.inc, self.lab("round", [round_body, "continue_round"])]

    def dec_by_flag(self, r, k, fl):
        """r -= k with underflow flag: for the rigged constant comparison."""
        return pairs(*[self.label(f"k{i}", [[r.decnz, f"break_k{i}"], fl.inc]) for i in range(k)])


def build(target_const=None) -> OddPerfect:
    OddPerfect.target_const = target_const
    m = OddPerfect()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "sum4", "kw": {"target_const": 4}, "expect_halt": True, "note": "halt iff proper-divisor sum = 4: n = 9 (1 + 3)"},
    {"tag": "sum1", "kw": {"target_const": 1}, "expect_halt": True, "note": "halt iff proper-divisor sum = 1: n = 3 (prime)"},
    {"tag": "sum2", "kw": {"target_const": 2}, "expect_halt": False, "note": "no odd n has proper-divisor sum 2"},
]

if __name__ == "__main__":
    cli("oddperfect", build, HERE, RIGS, budget=200_000_000)
