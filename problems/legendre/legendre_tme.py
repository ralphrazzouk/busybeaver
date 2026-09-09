#!/usr/bin/python3
"""Legendre's conjecture compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    n = 0; p = 1
    round:  n += 1; found := 0; cnt := 2n                # candidates n²+1 … n²+2n
            while cnt ≠ 0:
                p += 1
                d := 2; c := p − 2                        # trial divisors 2 … p−1
                composite := 0
                while c ≠ 0:  r := p; r := r mod d (by subtraction);
                              if r == 0: composite := 1, leave; d += 1
                if composite == 0: found := 1
            if found == 0: halt                          # an interval without a prime
            p += 1 (skip the next square); n += 1

Halts iff some n has no prime in (n², (n+1)²). Registers: n p cnt fnd d c r fl s.

    python legendre_tme.py               # build
    python legendre_tme.py --check [N]   # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "p", "cnt", "fnd", "d", "c", "r", "fl", "s"]


class Legendre(Program):
    probe = None   # None: the real machine; an int N: halt when n reaches N (rig)

    @subroutine
    def main(self):
        n, p, cnt, fnd, d, c, r, fl = (self.reg(x) for x in REGS[:8])

        # r := p mod d; fell out of the while → r == 0 → d | p → composite: leave the divisor loop
        modloop = self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, d, fl),
            self.lab("fl", [[fl.decnz, pairs(self.zero(fl), "break_M")], d.inc]), d.decnz)))
        divisible = self.lab("M", [modloop, pairs(self.zero(c), "break_D")])   # composite: stop trying divisors

        per_divisor = pairs(
            self.zero(r), self.copy_add(p, r),
            divisible,
            d.inc,
        )
        # D: while c ≠ 0 try divisor d; broken out of (c zeroed) when a divisor is found.
        # Falling out normally (c exhausted, no divisor) means p is prime → fnd := 1.
        dl = self.seq_id(self.while_decnz(c, per_divisor))
        primality = self.lab("D", [dl, fnd.inc])

        per_candidate = pairs(
            p.inc,
            self.zero(d), d.inc, d.inc,
            self.zero(c), self.copy_add(p, c), c.decnz, c.decnz,
            primality,
            d.inc,       # atom neighbour (d is reset at the next candidate)
        )

        # fnd == 0 after the interval → halt; else reset it
        verdict = self.lab("V", [[fnd.decnz, pairs(self.zero(fnd), "break_V")], "halt"])

        # cnt := 2(n+1) is computed from the old n so that the label at the end pairs with `n.inc`
        round_body = pairs(
            self.zero(cnt), self.copy_add(n, cnt, cnt), cnt.inc, cnt.inc,
            self.while_decnz(cnt, per_candidate),
            verdict if self.probe is None else self.probe_block(n, fnd),
            p.inc,      # skip (n+1)², the value after the last candidate
            n.inc,
        )
        return [p.inc, self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, n, fnd):
        """Rig: halt after the interval for n = probe (old n = probe − 1 here). A copy of n is
        counted down probe − 1 times; if that succeeds and one more decrement fails, n == probe − 1."""
        chain = [[fnd.decnz, pairs(self.zero(fnd), "break_P")], "halt"]
        for _ in range(self.probe - 1):
            chain = [fnd.decnz, chain]
        return self.lab("P", [pairs(self.zero(fnd), self.copy_add(n, fnd), chain), fnd.inc])


def build(probe=None) -> Legendre:
    Legendre.probe = probe
    m = Legendre()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "probe2", "kw": {"probe": 2}, "expect_halt": True, "note": "halts after the interval for n = 2 (candidates 5..8)"},
    {"tag": "probe3", "kw": {"probe": 3}, "expect_halt": True, "note": "halts after the interval for n = 3 (candidates 10..15)"},
]

if __name__ == "__main__":
    cli("legendre", build, HERE, RIGS, budget=300_000_000)
