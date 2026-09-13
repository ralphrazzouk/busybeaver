#!/usr/bin/python3
"""Lehmer's totient problem in 129 states: flag-free divisibility, no counters, six registers.

Registers n phi k d r s. φ(n) is counted as #{K ∈ 1 … n−1 : gcd(K, n) = 1}, coprimality by trial
division with the divisor counting down from K; the verdict divides n − 1 by φ(n) counting the
quotient.

    n = 2
    round:  k := n (copy)
            while k ≠ 0:                                  # K := k − 1 (the loop's decnz): n−1 … 0
                r := k, d := k (move); if d = 0 skip (K = 0 does not count) else
                D: while d ≠ 0:                          # D = d … 1, the body sees d = D − 1
                       r := k (move; k = K was rebuilt by the previous test)
                       M1: while r ≠ 0: k += 1; d := s; while d ≠ 0: d −= 1; s += 1; if r == 0 leave M1; r −= 1; k += 1
                       -- exact: D ∣ K, s = D − 1.  if s ≠ 0 (D ≥ 2): r := n (move)
                            M2: the same subtraction of D from r, rebuilding n
                            -- exact: D ∣ n too, gcd > 1: s := 0, leave D (phi unchanged)
                       d := s (restore after an underflow of M1 or M2)
                   -- fell out: only D = 1 divided both: phi += 1
            r := n (move); r −= 1; phi −= 1                         # divide n − 1 by φ = phi + 1
            V: while r ≠ 0: n += 1; d += 1; phi := s; while phi ≠ 0: phi −= 1; s += 1; if r == 0 leave V; r −= 1; n += 1
               -- exact: φ ∣ n − 1 with quotient d.  if d ≥ 2 halt   (d = 1 iff φ = n − 1 iff n prime)
            phi := 0; s := 0; d := 0; n += 2                        # n was rebuilt to n − 1

Halts iff some composite n has φ(n) ∣ n − 1. Compared with the tested 151: no flag `fl`, no
coprimality flag `cop` (a shared divisor leaves the divisor loop, skipping the count), no divisor
counter `cd` (d counts itself down), and the composite test is the quotient of the division that
decides divisibility. framework 55 + decision DAG 74.

    python lehmer129_tme.py             # build machines/lehmer129_tme.tm
    python lehmer129_tme.py --check [N] # rigs: halt iff φ(n) = t, for t = 1, 2, 4, 6 (n = 2, 3, 5, 7); never for t = 3, 5
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "phi", "k", "d", "r", "s"]


class Lehmer129(Program):
    shift = -1                # −1: Lehmer's problem, φ(n) | n − 1. 0 and +1 are rigs
    require_composite = True  # False is a rig: primes count, so it halts at n = 2
    phi_target = None         # a rig: halt when φ(n) equals this constant, ignoring the verdict

    @subroutine
    def main(self):
        n, phi, k, d, r, s = (self.reg(x) for x in REGS)
        S = self.seq_id
        step1 = S(self.while_decnz(d, pairs(s.inc, self.if_not_decnz(r, "break_M1"), k.inc)))
        mod1 = S(self.while_decnz(r, pairs(k.inc, self.move_add(s, d), step1)))
        step2 = S(self.while_decnz(d, pairs(s.inc, self.if_not_decnz(r, "break_M2"), n.inc)))
        mod2 = S(self.while_decnz(r, pairs(n.inc, self.move_add(s, d), step2)))
        ntest = self.lab("M2", [mod2, pairs(self.zero(s), "break_D")])
        ktest = self.lab("M1", [mod1, [s.decnz, pairs(self.move_add(n, r), s.inc, ntest)]])
        per_divisor = pairs(self.move_add(k, r), [ktest, S(self.move_add(s, d))])
        divloop = self.lab("D", [S(self.while_decnz(d, per_divisor)), phi.inc])
        kbody = pairs(self.move_add(k, r, d), [d.decnz, [d.inc, divloop]])
        kloop = S(self.while_decnz(k, kbody))
        vstep = S(self.while_decnz(phi, pairs(s.inc, self.if_not_decnz(r, "break_V"), n.inc)))
        vloop = S(self.while_decnz(r, pairs(n.inc, d.inc, self.move_add(s, phi), vstep)))
        if self.phi_target is not None:
            chain = [[phi.decnz, pairs(self.zero(phi), "break_L")], "halt"]
            for _ in range(self.phi_target):
                chain = [phi.decnz, chain]
            verdict = [self.lab("L", [chain, phi.inc]), self.zero(phi), n.inc]
        else:
            tail = [d.decnz, [d.decnz, "halt"]] if self.require_composite else "halt"
            fix = [r.decnz] if self.shift < 0 else [r.inc] if self.shift > 0 else []
            verdict = [self.move_add(n, r), *fix, phi.decnz, self.lab("V", [vloop, tail]),
                       self.zero(phi), self.zero(s), self.zero(d), *([n.inc] * (1 - self.shift))]
        round_body = pairs(self.copy_add(n, k), kloop, *verdict)
        return [n.inc, n.inc, self.lab("round", [round_body, "continue_round"])]


def build(shift=-1, require_composite=True, phi_target=None) -> Lehmer129:
    Lehmer129.shift = shift
    Lehmer129.require_composite = require_composite
    Lehmer129.phi_target = phi_target
    m = Lehmer129()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "phi1", "kw": {"phi_target": 1}, "expect_halt": True, "note": "halt iff φ(n) = 1: first at n = 2"},
    {"tag": "phi2", "kw": {"phi_target": 2}, "expect_halt": True, "note": "halt iff φ(n) = 2: first at n = 3"},
    {"tag": "phi4", "kw": {"phi_target": 4}, "expect_halt": True, "note": "halt iff φ(n) = 4: first at n = 5"},
    {"tag": "phi6", "kw": {"phi_target": 6}, "expect_halt": True, "note": "halt iff φ(n) = 6: first at n = 7"},
    {"tag": "phi3", "kw": {"phi_target": 3}, "expect_halt": False, "note": "halt iff φ(n) = 3: impossible"},
    {"tag": "phi5", "kw": {"phi_target": 5}, "expect_halt": False, "note": "halt iff φ(n) = 5: impossible (φ is even beyond n = 2)"},
    {"tag": "primes_count", "kw": {"require_composite": False}, "expect_halt": True,
     "note": "φ(n) | n − 1 without the composite test: halts at n = 2 (φ(2) = 1)"},
]


def trace(budget: int) -> bool:
    """The φ rigs halt at the first n with φ(n) = t, n intact; the composite-free rig halts at n = 2
    with n rebuilt to n − 1 = 1 and the quotient d = 1."""
    from bb.tme import decode_regs, run_variant
    from reference import totient

    ok = True
    for t in (1, 2, 4, 6):
        want = next(m for m in range(2, 100) if totient(m) == t)
        _, halted, steps, cells, _ = run_variant(build, f"lehmer129_phi{t}", budget, phi_target=t)
        regs = decode_regs(cells, REGS)
        good = halted and regs["n"] == want
        ok &= good
        print(f"  halt registers [phi{t}]: {regs} after {steps:,} steps (want n = {want})  {'OK' if good else 'MISMATCH'}")
    _, halted, steps, cells, _ = run_variant(build, "lehmer129_primes", budget, require_composite=False)
    regs = decode_regs(cells, REGS)
    good = halted and regs["n"] == 1 and regs["d"] == 1
    ok &= good
    print(f"  halt registers [primes_count]: {regs} after {steps:,} steps (want n = 1 (rebuilt n − 1), d = 1)  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("lehmer129", build, HERE, RIGS, budget=2_000_000_000, trace=trace)
