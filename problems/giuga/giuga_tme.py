#!/usr/bin/python3
"""Giuga's conjecture as a TMBuilder register program.

No composite n has 1^(n−1) + 2^(n−1) + … + (n−1)^(n−1) ≡ −1 (mod n). Registers n i e a b sum d r c s.

    n = 3
    round:  sum := 0
            for i = 1 .. n−1:                       # c counts down from n−1
                a := 1
                repeat n−1 times (e counts down):   a := a·i mod n
                    b := 0; repeat a times: b += i; b := b mod n;  a := b
                sum := (sum + a) mod n
            if sum + 1 == n:                        # the congruence
                for d = 2 .. n−1 (c counts down):  if n mod d == 0: HALT   # composite
            n += 1

`x mod m` (m preserved) is the flag-free loop of Lehmer 129 and Zaremba 153: m counts itself down into s while x is decremented; the failing decrement of x is detected inline; then x += s, m += s, x −= 1 leaves the remainder.

Rigs: shift 1 (the conjecture) → no halt; shift 4 (residue n − 4, i.e. 0 at n = 4) halts at n = 4; shift 3 at n = 6; shift 2 never within reach (no composite n ≤ 120 has residue n − 2); the conjecture without the compositeness test halts at n = 3.

    python giuga_tme.py             # build machines/giuga_tme.tm
    python giuga_tme.py --check [N]
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "i", "e", "a", "b", "sum", "d", "r", "c", "s"]


class Giuga(Program):
    shift = 1                 # halt when sum + shift == n; 1 is the conjecture
    require_composite = True

    def mod(self, name, x, m):
        """x := x mod m, m preserved (x ≥ 0, m ≥ 1). Uses scratch s."""
        s = self.reg("s")
        S = self.seq_id
        sub = S(self.while_decnz(m, pairs(s.inc, self.if_not_decnz(x, "break_" + name))))
        loop = self.lab(name, [sub, pairs(self.move_add(s, m), "continue_" + name)])
        return pairs(loop, self.move_add(s, x, m), x.decnz)

    @subroutine
    def main(self):
        n, i, e, a, b, sm, d, r, c, s = (self.reg(x) for x in REGS)
        S = self.seq_id
        # a := a·i mod n
        mul = pairs(S(self.while_decnz(a, pairs(self.copy_add(i, b), self.mod("MB", b, n)))), self.move_add(b, a))
        # a := i^(n−1) mod n
        power = pairs(self.zero(a), a.inc, self.copy_add(n, e), e.decnz, S(self.while_decnz(e, mul)))
        ibody = pairs(i.inc, power, self.move_add(a, sm), self.mod("MS", sm, n))
        iloop = pairs(self.copy_add(n, c), c.decnz, S(self.while_decnz(c, ibody)), self.zero(i))
        # composite test: some d in 2..n−1 divides n (c = n − 2 values of d)
        dbody = pairs(self.copy_add(n, r), self.mod("MD", r, d),
                      [r.decnz, pairs(self.zero(r), d.inc, "continue_D")], "halt")
        comp = pairs(self.zero(d), d.inc, d.inc, self.copy_add(n, c), c.decnz, c.decnz,
                     self.lab("D", [c.decnz, dbody]), self.zero(d))
        verdict_body = comp if self.require_composite else "halt"
        verdict = pairs(*[sm.inc] * self.shift, self.copy_add(n, c), self.if_eq(sm, c, verdict_body))
        round_body = pairs(iloop, verdict, self.zero(sm), n.inc)
        return [n.inc, n.inc, n.inc, self.lab("round", [round_body, "continue_round"])]


def build(shift=1, require_composite=True) -> Giuga:
    Giuga.shift = shift
    Giuga.require_composite = require_composite
    m = Giuga()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "shift4", "kw": {"shift": 4}, "expect_halt": True, "note": "residue n − 4: first composite is n = 4 (residue 0)"},
    {"tag": "shift3", "kw": {"shift": 3}, "expect_halt": True, "note": "residue n − 3: first composite is n = 6"},
    {"tag": "shift2", "kw": {"shift": 2}, "expect_halt": False, "note": "residue n − 2: no composite n ≤ 120 has it"},
    {"tag": "primes", "kw": {"require_composite": False}, "expect_halt": True, "note": "without the compositeness test: n = 3"},
]


def trace(budget: int) -> bool:
    from bb.tme import decode_regs, run_variant

    ok = True
    for tag, kw, want in (("shift4", {"shift": 4}, 4), ("shift3", {"shift": 3}, 6),
                          ("primes", {"require_composite": False}, 3)):
        _, halted, steps, cells, _ = run_variant(build, f"giuga_{tag}", budget, **kw)
        regs = decode_regs(cells, REGS)
        good = halted and regs["n"] == want
        ok &= good
        print(f"  halt registers [{tag}]: {regs} after {steps:,} steps (want n = {want})  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("giuga", build, HERE, RIGS, budget=2_000_000_000, trace=trace)
