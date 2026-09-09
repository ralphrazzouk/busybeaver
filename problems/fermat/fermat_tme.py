#!/usr/bin/python3
"""Fermat's Last Theorem compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    B = 1
    round:  n := min_exp − 1; cn := B
            while cn ≠ 0:                          # B exponents from min_exp
                n += 1; a := 0; ca := B
                while ca ≠ 0:                      # a = 1 … B
                    a += 1; PA := a**n; b := 0; cb := B
                    while cb ≠ 0:                  # b = 1 … B
                        b += 1; PS := PA; PS += b**n; c := 0; cc := B
                        C: while cc ≠ 0:           # c = 1 … B
                              c += 1; P := c**n; P −= PS
                              if underflow:  P < PS, try the next c
                              else if P ≠ 0: P > PS, leave C (no larger c can work)
                              else:          halt, a^n + b^n = c^n
            B += 1

Halts iff some a^n + b^n = c^n with n ≥ 3, i.e. iff Fermat's Last Theorem is false. Powers are built by repeated multiplication, multiplication by repeated addition; a^n is computed once per (n, a) and the c loop leaves as soon as c^n passes a^n + b^n, which is what makes the rigs reachable. Registers: B n cn a ca b cb c cc PA PS P ce fl s s2.

    python fermat_tme.py                 # build
    python fermat_tme.py --check [N]     # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["B", "n", "cn", "a", "ca", "b", "cb", "c", "cc", "PA", "PS", "P", "ce", "fl", "s", "s2"]


class Fermat(Program):
    min_exp = 3      # the real machine: exponents from 3. 1 and 2 are rigs with known solutions
    exp_count = None # exponents per round: None = B (the real machine); a constant is a rig
    probe = None     # a rig: halt at the end of the round with this bound

    @subroutine
    def main(self):
        B, n, cn, a, ca, b, cb, c, cc, PA, PS, P, ce, fl = (self.reg(x) for x in REGS[:14])
        pad = ce.inc          # harmless: ce is zeroed at the start of every power

        # C: c = 1 … B, leaving as soon as c**n > PS
        c_body = pairs(
            c.inc,
            self.pow_into(P, c, n),
            self.sub_flag(P, PS, fl),
            self.lab("F", [
                [fl.decnz, pairs(self.zero(fl), "break_F")],           # P < PS: next c
                self.lab("E", [[P.decnz, pairs(self.zero(P), "break_C")],  # P > PS: leave C
                               "halt"]),                               # P = PS: a solution
            ]), pad,
        )
        c_loop = self.lab("C", [self.seq_id(self.while_decnz(cc, c_body)), pad])

        b_body = pairs(
            b.inc,
            self.zero(PS), self.copy_add(PA, PS),
            self.pow_into(P, b, n), self.move_add(P, PS),
            self.zero(c), self.zero(cc), self.copy_add(B, cc),
            c_loop, pad,
        )
        a_body = pairs(
            a.inc,
            self.pow_into(PA, a, n),
            self.zero(b), self.zero(cb), self.copy_add(B, cb),
            self.while_decnz(cb, b_body),
        )
        n_body = pairs(
            n.inc,
            self.zero(a), self.zero(ca), self.copy_add(B, ca),
            self.while_decnz(ca, a_body),
        )
        round_body = pairs(
            self.zero(n), *self.incs(n, self.min_exp - 1),
            self.zero(cn),
            *(self.incs(cn, self.exp_count) if self.exp_count is not None else [self.copy_add(B, cn)]),
            self.while_decnz(cn, n_body),
            *([self.probe_block(B, P), pad] if self.probe is not None else []),
            B.inc,
        )
        return [B.inc, self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, B, scratch):
        """Rig: halt at the end of the round with bound `probe`. A copy of B is counted down
        `probe` times; reaching 0 exactly means B = probe."""
        chain = [[scratch.decnz, pairs(self.zero(scratch), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [scratch.decnz, chain]
        return self.lab("P", [pairs(self.zero(scratch), self.copy_add(B, scratch), chain), scratch.inc])


def build(min_exp: int = 3, exp_count=None, probe=None) -> Fermat:
    Fermat.min_exp = min_exp
    Fermat.exp_count = exp_count
    Fermat.probe = probe
    m = Fermat()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "exp1", "kw": {"min_exp": 1}, "expect_halt": True,
     "note": "exponents from 1: halts on 1¹ + 1¹ = 2¹ at bound 2"},
    {"tag": "exp2", "kw": {"min_exp": 2, "exp_count": 1}, "expect_halt": True,
     "note": "exponent 2 only: halts on 3² + 4² = 5² at bound 5"},
    {"tag": "cubes", "kw": {"exp_count": 1, "probe": 4}, "expect_halt": True,
     "note": "exponent 3 only, halting at the end of bound 4: no a³ + b³ = c³ with a, b, c ≤ 4"},
    {"tag": "probe2", "kw": {"probe": 2}, "expect_halt": True,
     "note": "the real exponent range, halting at the end of bound 2"},
]


def trace(budget: int) -> bool:
    """The (n, a, b, c) each rigged machine halts on, decoded from its tape, must be the tuple
    reference.py predicts."""
    from bb.tme import decode_regs, run_variant
    from reference import search

    ok = True
    for tag, kw, ref_exp in (("exp1", {"min_exp": 1}, 1),
                             ("exp2", {"min_exp": 2, "exp_count": 1}, 2)):
        _, halted, steps, cells, _ = run_variant(build, f"fermat_{tag}", budget, **kw)
        r = decode_regs(cells, REGS)
        got = (r["n"], r["a"], r["b"], r["c"])
        want = search(12, ref_exp)
        good = halted and got == want
        ok &= good
        print(f"  halt tuple [{tag}]: (n,a,b,c) = {got}, expected {want}, at {steps:,} steps"
              f"  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("fermat", build, HERE, RIGS, budget=30_000_000_000, trace=trace)
