#!/usr/bin/python3
"""Goldbach's conjecture compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    E := 4 − step
    round:  E += step; p := 1; cp := E − 3
            PL: while cp ≠ 0:                    # p = 2 … E−2
                    p += 1; q := E − p
                    P1: if p is composite, next p
                    P2: if q is composite, next p
                    leave PL                    , p + q = E, this E is fine
                halt                            , no pair for this E

Falling out of the p loop is exactly "no pair", so the halt is the loop's own continuation and no found-flag register is needed. Primality is trial division by repeated subtraction; a divisor breaks out of the Pi block, which lands at the next p.

Registers: E p cp q d cd r fl s. With `step` 2 this is Goldbach; with `step` 1 the same search runs over every integer and must halt at 11, which is the main rig.

    python goldbach_tme.py                 # build
    python goldbach_tme.py --check [N]     # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["E", "p", "cp", "q", "d", "cd", "r", "fl", "s"]


class Goldbach(Program):
    step = 2      # 2: Goldbach. 1: the rig that must halt at 11
    probe = None  # a rig: halt at the end of the round with this E

    def primality(self, v, name, then):
        """Trial division on `v`. Falls through to `then` iff v is prime; a divisor leaves the
        block, which lands after `then`. Assumes v ≥ 2 (true here: 2 ≤ p, q ≤ E−2)."""
        d, cd, r, fl = (self.reg(x) for x in ("d", "cd", "r", "fl"))
        # r := v mod d, leaving the M block early unless it divides exactly
        modloop = self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, d, fl),
            self.lab("f" + name, [[fl.decnz, pairs(self.zero(fl), "break_M" + name)], d.inc]),
            d.decnz)))
        divisible = self.lab("M" + name, [modloop, pairs(self.zero(cd), "break_" + name)])
        per_divisor = pairs(self.zero(r), self.copy_add(v, r), divisible, d.inc)
        return pairs(
            self.zero(d), d.inc, d.inc,                                  # d := 2
            self.zero(cd), self.copy_add(v, cd), cd.decnz, cd.decnz,     # cd := v − 2
            self.lab(name, [self.seq_id(self.while_decnz(cd, per_divisor)), then]),
            r.inc,                                                       # atom neighbour
        )

    @subroutine
    def main(self):
        E, p, cp, q, d, cd, r, fl = (self.reg(x) for x in REGS[:8])

        p_body = pairs(
            p.inc,
            self.zero(q), self.copy_add(E, q), self.sub_flag(q, p, fl),  # q := E − p, no underflow
            self.primality(p, "P1", self.primality(q, "P2", pairs(r.inc, "break_PL"))),
        )
        # falling out of the p loop means no pair was found for this E
        p_loop = self.lab("PL", [self.seq_id(self.while_decnz(cp, p_body)), "halt"])
        round_body = pairs(
            *self.incs(E, self.step),
            self.zero(p), p.inc,
            self.zero(cp), self.copy_add(E, cp), self.dec_by(cp, 3),   # cp := E − 3
            p_loop, r.inc,
            *([self.probe_block(E, cd), r.inc] if self.probe is not None else []),
        )
        return [*self.incs(E, 4 - self.step), self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, E, scratch):
        """Rig: halt at the end of the round with E = probe (reached only if that E had a pair)."""
        chain = [[scratch.decnz, pairs(self.zero(scratch), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [scratch.decnz, chain]
        return self.lab("P", [pairs(self.zero(scratch), self.copy_add(E, scratch), chain), scratch.inc])


def build(step: int = 2, probe=None) -> Goldbach:
    Goldbach.step = step
    Goldbach.probe = probe
    m = Goldbach()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "step1", "kw": {"step": 1}, "expect_halt": True,
     "note": "every integer, not just the even ones: must halt at 11, the first that is not a sum of two primes"},
    {"tag": "probe20", "kw": {"probe": 20}, "expect_halt": True,
     "note": "halts at the end of E = 20, so every even E ≤ 20 found a pair"},
]


def trace(budget: int) -> bool:
    """The E the step-1 machine halts on must be 11, and the probe must stop at E = 20."""
    from bb.tme import decode_regs, run_variant
    from reference import search

    ok = True
    for tag, kw, want in (("step1", {"step": 1}, search(200, 1)), ("probe20", {"probe": 20}, 20)):
        _, halted, steps, cells, _ = run_variant(build, f"goldbach_{tag}", budget, **kw)
        got = decode_regs(cells, REGS)["E"]
        good = halted and got == want
        ok &= good
        print(f"  halt at E [{tag}]: {got}, expected {want}, after {steps:,} steps"
              f"  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("goldbach", build, HERE, RIGS, budget=20_000_000_000, trace=trace)
