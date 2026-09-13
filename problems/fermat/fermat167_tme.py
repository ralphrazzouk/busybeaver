#!/usr/bin/python3
"""Fermat's Last Theorem in 167 states: variables count themselves down, c unbounded, flag-free comparison.

Registers B n a b c PS P ce s s2. The counters cn ca cb cc of the 211 are gone: n, a, b are copied
from the bound and count themselves down (the loop's own decrement gives the body the value less
one, so the powers use base + 1 and exponent n' + min_exp), b ranges over 1 … a (any solution can be
ordered a ≥ b), and c is not bounded at all: the c loop leaves as soon as cⁿ > aⁿ + bⁿ.

    round:  B += 1; n' := B                          # exponents n = n' + 2 for n' = B … 1, i.e. B+2 … 3
            while n' ≠ 0:  a' := B                   # a = a' + 1 for a' = B−1 … 0
                while a' ≠ 0:  b' := a' + 1          # b = b' + 1 ≤ a
                    while b' ≠ 0:
                        PS := (a'+1)ⁿ; P := (b'+1)ⁿ; PS += P (moved)
                        C: c += 1; P := (c+1)ⁿ                       # c = 2, 3, …
                           L: while PS ≠ 0: PS −= 1; s += 1; if P == 0 (cⁿ < PS) leave L
                              -- fell out: PS := s; if P ≠ 0 (cⁿ > PS) leave C else halt
                           PS := s; again
                        c := 0

Halts iff some aⁿ + bⁿ = cⁿ with n ≥ 3. Powers are built by repeated multiplication (dst *= base+1
is dst := dst·base + dst, one increment more than dst *= base) and multiplication by repeated
addition. Compared with the tested 211: no underflow flag `fl`, no counters cn ca cb cc, no PA
(aⁿ is recomputed per b, cheaper than the copy), and the comparison is flag-free. framework 65 +
decision DAG 102.

    python fermat167_tme.py             # build machines/fermat167_tme.tm
    python fermat167_tme.py --check [N] # rigs: exponents from 1 halt on 1+1=2; exponent 2 only halts on 3²+4²=5²; probes
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["B", "n", "a", "b", "c", "PS", "P", "ce", "s", "s2"]


class Fermat167(Program):
    min_exp = 3       # the real machine: exponents from 3. 1 and 2 are rigs with known solutions
    exp_count = None  # exponents per round: None = B (the real machine); a constant is a rig
    probe = None      # a rig: halt at the end of the round with this bound

    @subroutine
    def mul1_into(self, dst, base):
        """dst *= base + 1 (base preserved): dst := dst·base + dst."""
        s2 = self.reg("s2")
        return [self.while_decnz(dst, s2.inc), self.while_decnz(s2, pairs(self.copy_add(base, dst), dst.inc))]

    @subroutine
    def pow1_into(self, dst, base, e, plus):
        """dst := (base + 1) ** (e + plus); ce is 0 on entry (exhausted by the previous power)."""
        ce = self.reg("ce")
        return [*self.incs(ce, plus), self.zero(dst), dst.inc, self.copy_add(e, ce), self.while_decnz(ce, self.mul1_into(dst, base))]

    @subroutine
    def main(self):
        B, n, a, b, c, PS, P, ce, s, s2 = (self.reg(x) for x in REGS)
        S = self.seq_id
        k = self.min_exp
        cunit = S(self.while_decnz(PS, pairs(s.inc, self.if_not_decnz(P, "break_L"))))
        L = self.lab("L", [cunit, pairs(self.move_add(s, PS), [[P.decnz, "break_C"], "halt"])])
        c_body = pairs(c.inc, self.pow1_into(P, c, n, k), [L, S(self.move_add(s, PS))], "continue_C")
        c_loop = self.lab("C", [c_body, c.inc])     # the cdr is dead: the body never falls through
        b_body = pairs(self.pow1_into(PS, a, n, k), self.pow1_into(P, b, n, k), self.move_add(P, PS), [c_loop, S(self.zero(c))])
        a_body = pairs(self.copy_add(a, b), b.inc, self.while_decnz(b, b_body))
        n_body = pairs(self.copy_add(B, a), self.while_decnz(a, a_body))
        n_init = self.copy_add(B, n) if self.exp_count is None else pairs(*self.incs(n, self.exp_count))
        round_body = pairs(B.inc, n_init, self.while_decnz(n, n_body),
                           *([self.probe_block(B, ce), S(self.zero(ce))] if self.probe is not None else []))
        return [self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, B, scratch):
        """Rig: halt at the end of the round with bound `probe`."""
        chain = [[scratch.decnz, pairs(self.zero(scratch), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [scratch.decnz, chain]
        return self.lab("P", [pairs(self.copy_add(B, scratch), chain), scratch.inc])


def build(min_exp: int = 3, exp_count=None, probe=None) -> Fermat167:
    Fermat167.min_exp = min_exp
    Fermat167.exp_count = exp_count
    Fermat167.probe = probe
    m = Fermat167()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "exp1", "kw": {"min_exp": 1}, "expect_halt": True, "note": "exponents from 1: halts on 1¹ + 1¹ = 2¹ at bound 1"},
    {"tag": "exp2", "kw": {"min_exp": 2, "exp_count": 1}, "expect_halt": True, "note": "exponent 2 only: halts on 4² + 3² = 5² at bound 4"},
    {"tag": "cubes", "kw": {"exp_count": 1, "probe": 4}, "expect_halt": True,
     "note": "exponent 3 only, halting at the end of bound 4: no a³ + b³ = c³ with a, b ≤ 4"},
    {"tag": "probe2", "kw": {"probe": 2}, "expect_halt": True, "note": "the real exponent range, halting at the end of bound 2"},
]


def trace(budget: int) -> bool:
    """The decoded (a, b, c) at the rigged halts (registers hold a − 1, b − 1, c − 1) are the known
    solutions, with PS = aⁿ + bⁿ."""
    from bb.tme import decode_regs, run_variant

    ok = True
    for tag, kw, want in (("exp1", {"min_exp": 1}, (1, 1, 2, 2)), ("exp2", {"min_exp": 2, "exp_count": 1}, (4, 3, 5, 25))):
        _, halted, steps, cells, _ = run_variant(build, f"fermat167_{tag}", budget, **kw)
        r = decode_regs(cells, REGS)
        got = (r["a"] + 1, r["b"] + 1, r["c"] + 1, r["PS"])
        good = halted and got == want
        ok &= good
        print(f"  halt registers [{tag}]: (a, b, c, aⁿ+bⁿ) = {got} after {steps:,} steps (want {want})  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("fermat167", build, HERE, RIGS, budget=60_000_000_000, trace=trace)
