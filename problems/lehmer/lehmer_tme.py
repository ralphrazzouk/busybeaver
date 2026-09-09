#!/usr/bin/python3
"""Lehmer's totient problem compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    n = 2
    round:  phi := 0; k := n
            while k ≠ 0:                       # k = n, n−1, …, 1
                cop := 1; d := 2; cd := k − 1
                while cd ≠ 0:                  # trial divisors d = 2 … k
                    if d | k and d | n: cop := 0, leave    # gcd(k, n) > 1
                    d += 1
                phi += cop                     # cop = 1 iff k is coprime to n
            r := n − 1
            if phi | r:                        # φ(n) divides n − 1
                r := n − 1 − phi
                if r ≠ 0: halt                 # φ(n) ≠ n − 1, so n is composite
            n += 1

Halts iff some composite n has φ(n) | n − 1. Two things keep this small: φ is *counted* rather than factored, so the only arithmetic is divisibility by repeated subtraction; and primality is free, because φ(n) = n − 1 exactly when n is prime, so the composite test is a subtraction of a number already computed.

Registers: n phi k cop d cd r fl s.

    python lehmer_tme.py                 # build
    python lehmer_tme.py --check [N]     # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "phi", "k", "cop", "d", "cd", "r", "fl", "s"]


class Lehmer(Program):
    shift = -1                # −1: Lehmer's problem, φ(n) | n − 1. 0 and +1 are rigs
    require_composite = True  # False is a rig: primes count, so it halts at n = 2
    phi_target = None         # a rig: halt when φ(n) equals this constant, ignoring the verdict

    def mod_test(self, small, target):
        """r mod `small`, `small` preserved. Falls through iff it divides r exactly; otherwise
        breaks out of `target`. r is 0 on both exits."""
        r, fl = self.reg("r"), self.reg("fl")
        return self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, small, fl),
            self.lab("f" + target, [[fl.decnz, pairs(self.zero(fl), "break_" + target)], small.inc]),
            small.decnz)))

    @subroutine
    def main(self):
        n, phi, k, cop, d, cd, r = (self.reg(x) for x in REGS[:7])

        # S: this divisor is shared by k and n → not coprime. Both tests break to the same
        # target, so no nested label needs a pad and the divisor loop stays flat.
        share = self.lab("S", pairs(
            self.zero(r), self.copy_add(k, r), self.mod_test(d, "S"),
            self.zero(r), self.copy_add(n, r), self.mod_test(d, "S"),
            self.zero(cop), "break_D"))

        # D: the divisor loop. Leaving it early means cop was zeroed, and `phi += cop` in the
        # cdr is skipped, which is exactly right, since it would add nothing.
        divisors = self.lab("D", [self.seq_id(self.while_decnz(cd, pairs(share, d.inc))),
                                  self.seq_id(self.move_add(cop, phi))])

        k_loop = self.while_decnz(k, pairs(
            k.inc,
            cop.inc,                                          # cop := 1 (it is 0 here)
            self.zero(d), d.inc, d.inc,                       # d := 2
            self.zero(cd), self.copy_add(k, cd), cd.decnz,    # cd := k − 1
            divisors,
            k.decnz))

        round_body = pairs(
            self.zero(phi), self.copy_add(n, k),              # k := n (k is 0)
            k_loop,
            self.verdict(n, phi, r),
            n.inc,                                            # atom neighbour for the label
        )
        return [n.inc, n.inc, self.lab("round", [round_body, "continue_round"])]

    def verdict(self, n, phi, r):
        """V: halt iff φ(n) | n + shift and (unless rigged) n is composite."""
        if self.phi_target is not None:
            return self.phi_eq_block(phi)
        composite = pairs(self.copy_add(n, r), r.decnz,       # r := n − 1 (r is 0)
                          self.sub_flag(r, phi, self.reg("fl")),
                          [r.decnz, "halt"])                  # r ≠ 0 → φ(n) ≠ n − 1 → composite
        return self.lab("V", [
            pairs(self.zero(r), self.copy_add(n, r),
                  *([r.decnz] if self.shift < 0 else [r.inc] if self.shift > 0 else []),
                  self.mod_test(phi, "V")),
            composite if self.require_composite else "halt"])

    def phi_eq_block(self, phi):
        """Rig: halt when φ(n) == phi_target. φ is counted down that many times; reaching 0
        exactly means equality. φ is rebuilt from scratch every round, so destroying it is free."""
        chain = [[phi.decnz, pairs(self.zero(phi), "break_L")], "halt"]
        for _ in range(self.phi_target):
            chain = [phi.decnz, chain]
        return self.lab("L", [chain, phi.inc])


def build(shift=-1, require_composite=True, phi_target=None) -> Lehmer:
    Lehmer.shift = shift
    Lehmer.require_composite = require_composite
    Lehmer.phi_target = phi_target
    m = Lehmer()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "phi2", "kw": {"phi_target": 2}, "expect_halt": True,
     "note": "halt iff φ(n) = 2: first at n = 3"},
    {"tag": "phi3", "kw": {"phi_target": 3}, "expect_halt": False,
     "note": "halt iff φ(n) = 3: no n has φ(n) = 3, so it must not halt"},
    {"tag": "phi5", "kw": {"phi_target": 5}, "expect_halt": False,
     "note": "halt iff φ(n) = 5: likewise impossible (φ is even beyond n = 2)"},
    {"tag": "phi1", "kw": {"phi_target": 1}, "expect_halt": True,
     "note": "halt iff φ(n) = 1: first at n = 2"},
    {"tag": "shift0", "kw": {"shift": 0}, "expect_halt": True,
     "note": "composite n with φ(n) | n instead: halts at n = 4, the first composite (φ(4) = 2 | 4)"},
    {"tag": "primes_ok", "kw": {"require_composite": False}, "expect_halt": True,
     "note": "compositeness not required: halts at n = 2, since φ(2) = 1 divides 1"},
]


def _run(tag: str, kw: dict, budget: int):
    """Run a variant from the blank tape, returning (halted, steps, final registers)."""
    from bb.nqltm import NqlMachine
    from bb.tme import decode_regs, export

    m = build(**kw)
    path = os.path.join(ROOT, "scratch", "tme", f"lehmer_{tag}.tm")
    export(m.tm, path)
    mm = NqlMachine.load(path)
    table = mm.table
    tape: dict = {}
    head = q = 0
    for step in range(budget):
        w0, d0, n0, w1, d1, n1 = table[q]
        w, d, nq = (w0, d0, n0) if tape.get(head, 0) == 0 else (w1, d1, n1)
        if w:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += d
        if nq == -1:
            return True, step + 1, decode_regs(tape, REGS)
        q = nq
    return False, budget, decode_regs(tape, REGS)


def trace(budget: int) -> bool:
    """The registers at each rigged halt must be the n that reference.py predicts, and the
    totient the machine computed for it must be the reference's φ(n)."""
    from reference import totient

    cases = [
        ("phi2", {"phi_target": 2}, 3),
        ("phi1", {"phi_target": 1}, 2),
        ("shift0", {"shift": 0}, 4),
        ("primes_ok", {"require_composite": False}, 2),
    ]
    ok = True
    for tag, kw, want_n in cases:
        halted, steps, regs = _run(tag, kw, budget)
        good = halted and regs["n"] == want_n
        # φ is destroyed by the phi_target rigs; elsewhere it must be the true totient
        if good and "phi_target" not in kw:
            good = regs["phi"] == totient(want_n)
        ok &= good
        print(f"  halt registers [{tag}]: n = {regs['n']} (expected {want_n}), "
              f"φ = {regs['phi']} at {steps:,}  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("lehmer", build, HERE, RIGS, budget=200_000_000, trace=trace)
