#!/usr/bin/python3
"""Goldbach's conjecture in 113 states: flag-free trial division, five registers.

Registers pp qq d r s. The pair (p, q) with p + q = E is held as pp = p and qq = q, and E itself is
never stored: the round's tail computes the next round's head from the pair that was found.

    boot:   qq := 2                                       # E = 4: head pp = 1, qq = 3
    round:  qq += pp (move), qq += r (move), qq += 1, pp += 1     # head: pp = 1, qq = E − 1
            PL: while qq ≠ 0:                             # q := q_prev − 1 (the loop's decnz), p := p_prev + 1
                    pp += 1
                    P1: r := pp, d := pp (move); d −= 1                  # P = p, divisors D = p−1 … 1
                        D1: while d ≠ 0:                                # the body sees d = D − 1
                               r := pp (move; the previous test left P in pp)
                               M1: while r ≠ 0:                          # one unit of D is the loop's decnz
                                      pp += 1; d := s (restore)
                                      while d ≠ 0: d −= 1; s += 1; if r == 0 leave M1; r −= 1; pp += 1
                                  -- exact: D ∣ P; s = D − 1.  s ≠ 0: composite, s := 0, leave D1 (next p)
                                  (s = 0: D = 1; `while d` with d = 0 falls out: prime)
                               d := s (restore after an underflow)
                        P2: the same for qq with two guards (`d −= 1` twice): q ≤ 1 is composite, and
                            q = 2 is prime without running the loop (then qq = 0 and r = 2 are left)
                        -- both prime: leave PL
                halt                                      # no pair for this E

After a find pp + qq + r = E (r = 2 exactly when q = 2 was found without rebuilding qq). Halts iff
some even E ≥ 4 is not a sum of two primes. Compared with the tested 166: no E, no candidate counter
cp, no divisor counter cd, no flag fl and no zeroing; the primality test is the flag-free
count-down division of the Legendre/odd-perfect machines. framework 52 + decision DAG 61.

    python goldbach113_tme.py             # build machines/goldbach113_tme.tm
    python goldbach113_tme.py --check [N] # rigs: step 1 halts at E = 11; probes 20 and 30 halt at those E
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["pp", "qq", "d", "r", "s"]


class Goldbach113(Program):
    step = 2      # 2: Goldbach. 1: the rig over every integer, which must halt at 11
    probe = None  # a rig: halt at the end of the round with E = probe

    def test(self, t, guards, name, then):
        """Trial division of P = t: r := P, d := P (moved), `guards` if-guard decrements of d (a failing
        one skips the loop: composite), then the divisor loop over D = d … 1. `then` runs iff P is prime;
        a proper divisor leaves the block, landing after `then`. The subtraction rebuilds t = P."""
        d, r, s = (self.reg(x) for x in ("d", "r", "s"))
        S = self.seq_id
        step = S(self.while_decnz(d, pairs(s.inc, self.if_not_decnz(r, "break_M" + name), t.inc)))
        modloop = S(self.while_decnz(r, pairs(t.inc, self.move_add(s, d), step)))
        verdict = [s.decnz, pairs(self.zero(s), "break_D" + name)]
        divtest = self.lab("M" + name, [modloop, verdict])
        per_divisor = pairs(self.move_add(t, r), [divtest, S(self.move_add(s, d))])
        divloop = self.lab("D" + name, [S(self.while_decnz(d, per_divisor)), then])
        g = [d.decnz, divloop]
        for _ in range(guards - 1):
            g = [d.decnz, g]
        return pairs(self.move_add(t, r, d), g)

    @subroutine
    def main(self):
        pp, qq, d, r, s = (self.reg(x) for x in REGS)
        S = self.seq_id
        body = pairs(pp.inc, self.test(pp, 1, "1", self.test(qq, 2, "2", "break_PL")))
        p_loop = self.lab("PL", [S(self.while_decnz(qq, body)), "halt"])
        rb = [self.move_add(pp, qq), self.move_add(r, qq), *([qq.inc] * (self.step - 1)), pp.inc, p_loop]
        boot = [qq.inc] * (4 - self.step)
        if self.probe is not None:
            chain = [[d.decnz, pairs(self.zero(d), "break_P")], "halt"]
            for _ in range(self.probe):
                chain = [d.decnz, chain]
            rb.append(self.lab("P", [pairs(self.copy_add(qq, d), self.copy_add(pp, d), self.copy_add(r, d), chain),
                                     S(self.zero(d))]))
        return [*boot, self.lab("round", [pairs(*rb), "continue_round"])]


def build(step: int = 2, probe=None) -> Goldbach113:
    Goldbach113.step = step
    Goldbach113.probe = probe
    m = Goldbach113()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "step1", "kw": {"step": 1}, "expect_halt": True,
     "note": "every integer, not just the even ones: must halt at 11, the first that is not a sum of two primes"},
    {"tag": "probe20", "kw": {"probe": 20}, "expect_halt": True, "note": "halts at the end of E = 20: every even E ≤ 20 found a pair"},
    {"tag": "probe30", "kw": {"probe": 30}, "expect_halt": True, "note": "halts at the end of E = 30"},
]


def trace(budget: int) -> bool:
    """The step-1 machine halts with pp = 11 (q exhausted); the probes halt on the smallest-p pair of
    E = 20 and E = 30 (3 + 17, 7 + 23)."""
    from bb.tme import decode_regs, run_variant
    from reference import search

    ok = True
    _, halted, steps, cells, _ = run_variant(build, "goldbach113_step1", budget, step=1)
    regs = decode_regs(cells, REGS)
    good = halted and regs["pp"] == search(200, 1) and regs["qq"] == 0
    ok &= good
    print(f"  halt registers [step1]: {regs} after {steps:,} steps (want pp = 11, qq = 0)  {'OK' if good else 'MISMATCH'}")
    for probe, want in ((20, (3, 17)), (30, (7, 23))):
        _, halted, steps, cells, _ = run_variant(build, f"goldbach113_probe{probe}", budget, probe=probe)
        regs = decode_regs(cells, REGS)
        good = halted and (regs["pp"], regs["qq"] + regs["r"]) == want
        ok &= good
        print(f"  halt registers [probe{probe}]: {regs} after {steps:,} steps (want p, q = {want})  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("goldbach113", build, HERE, RIGS, budget=20_000_000_000, trace=trace)
