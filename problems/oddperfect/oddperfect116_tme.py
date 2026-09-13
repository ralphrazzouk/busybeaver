#!/usr/bin/python3
"""No odd perfect number, 116-state variant: the 121-state program without three redundant resets.

Same program as `oddperfect_tme.py` (see its docstring), except that `sm`, `c`, and `r` are not
zeroed where they are provably already zero: `sm` and `c` are exhausted by the loops of the
previous round (`sm` by the final comparison, `c` by the divisor loop), and `r` is exhausted by
every exit of the mod loop. Removing the three `zero(...)` calls removes five DAG nodes.

Registers: n sm d c r fl s.

    python oddperfect116_tme.py             # build machines/oddperfect116_tme.tm
    python oddperfect116_tme.py --check [N] # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "sm", "d", "c", "r", "fl", "s"]


class OddPerfect116(Program):
    target_const = None   # None: halt iff sm == n; an int: halt iff sm == that constant (rigs)

    @subroutine
    def main(self):
        n, sm, d, c, r, fl = (self.reg(x) for x in REGS[:6])

        # r := n mod d by repeated subtraction; then if r == 0: sm += d
        modloop = self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, d, fl),
            self.lab("fl", [[fl.decnz, pairs(self.zero(fl), "break_M")], d.inc]), d.decnz)))
        divtest = self.lab("M", [modloop, self.seq_id(self.copy_add(d, sm))])

        # r is 0 here: the mod loop leaves it 0 on both exits, and it is 0 at boot
        per_divisor = pairs(
            self.copy_add(n, r),
            divtest,
            d.inc,
        )

        subtract = self.sub_flag(sm, n, fl) if self.target_const is None else self.dec_by_flag(sm, self.target_const, fl)
        final = pairs(
            subtract,
            self.lab("F", [[fl.decnz, pairs(self.zero(fl), "break_F")],
                           self.lab("E", [[sm.decnz, pairs(self.zero(sm), "break_E")], "halt"])]),
            n.inc,
        )

        # sm and c are 0 here: sm by the final comparison of the previous round (both non-halting
        # branches zero it), c by the exhausted divisor loop; both are 0 at boot
        round_body = pairs(
            self.zero(d), d.inc,
            self.copy_add(n, c), c.decnz,
            self.while_decnz(c, per_divisor),
            final,
            n.inc,
        )
        return [n.inc, self.lab("round", [round_body, "continue_round"])]

    def dec_by_flag(self, r, k, fl):
        return pairs(*[self.label(f"k{i}", [[r.decnz, f"break_k{i}"], fl.inc]) for i in range(k)])


def build(target_const=None) -> OddPerfect116:
    OddPerfect116.target_const = target_const
    m = OddPerfect116()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "sum4", "kw": {"target_const": 4}, "expect_halt": True, "note": "halt iff proper-divisor sum = 4: n = 9 (1 + 3)"},
    {"tag": "sum1", "kw": {"target_const": 1}, "expect_halt": True, "note": "halt iff proper-divisor sum = 1: n = 3 (prime)"},
    {"tag": "sum2", "kw": {"target_const": 2}, "expect_halt": False, "note": "no odd n has proper-divisor sum 2"},
]

if __name__ == "__main__":
    cli("oddperfect116", build, HERE, RIGS, budget=200_000_000)
