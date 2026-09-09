#!/usr/bin/python3
"""Perfect cuboid problem compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    B = 1
    round:  a := 0; ca := B
            while ca ≠ 0:                       # a = 1 … B
                a += 1; A2 := a·a; b := 0; cb := B
                while cb ≠ 0:                   # b = 1 … B
                    b += 1; B2 := b·b
                    Q1: if a²+b² is not a square, next b
                        c := 0; cc := B
                        while cc ≠ 0:           # c = 1 … B
                            c += 1; C2 := c·c
                            Q2: if a²+c² is not a square, next c
                            Q3: if b²+c² is not a square, next c
                            Q4: if a²+b²+c² is not a square, next c
                            halt               , a perfect cuboid
            B += 1

Each Qi is a loop subtracting 1, 3, 5, … from the value: reaching 0 exactly means a perfect square, and undershooting means it is not, which breaks out of Qi and lands after the whole chain, so a failure skips the remaining tests without any flag.

Registers: B a ca b cb c cc A2 B2 C2 r w fl s s2.

    python cuboid_tme.py                 # build
    python cuboid_tme.py --check [N]     # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["B", "a", "ca", "b", "cb", "c", "cc", "A2", "B2", "C2", "r", "w", "fl", "s", "s2"]


class Cuboid(Program):
    tests = 4     # conditions required: 4 is the real machine, 1 and 2 are rigs
    probe = None  # a rig: halt at the end of the round with this bound

    def square_block(self, name, setup, then):
        """`setup` puts the value in r and 1 in w. Falls through to `then` iff r is a perfect
        square; otherwise leaves the block, which lands after `then`, i.e. skips it."""
        r, w, fl = self.reg("r"), self.reg("w"), self.reg("fl")
        loop = self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, w, fl),
            self.lab("f" + name, [[fl.decnz, pairs(self.zero(fl), "break_" + name)], w.inc]),
            w.inc)))
        return pairs(setup, self.lab(name, [loop, then]), self.reg("w").inc)

    def value(self, *regs):
        """r := sum of `regs`, w := 1, the set-up every square test starts from."""
        r, w = self.reg("r"), self.reg("w")
        return pairs(self.zero(r), *[self.copy_add(x, r) for x in regs], self.zero(w), w.inc)

    @subroutine
    def main(self):
        B, a, ca, b, cb, c, cc, A2, B2, C2 = (self.reg(x) for x in REGS[:10])
        w = self.reg("w")
        pad = w.inc          # harmless: w is reset by every square test's set-up

        # innermost: the three tests that depend on c, then halt
        chain = "halt"
        if self.tests >= 4:
            chain = self.square_block("Q4", self.value(A2, B2, C2), chain)
        if self.tests >= 3:
            chain = self.square_block("Q3", self.value(B2, C2), chain)
        if self.tests >= 2:
            chain = self.square_block("Q2", self.value(A2, C2), chain)

        c_body = pairs(
            c.inc,
            self.zero(C2), self.copy_add(c, C2), self.mul_into(C2, c),
            chain, pad,
        )
        after_q1 = ("halt" if self.tests <= 1 else
                    pairs(self.zero(c), self.zero(cc), self.copy_add(B, cc),
                          self.while_decnz(cc, c_body)))

        b_body = pairs(
            b.inc,
            self.zero(B2), self.copy_add(b, B2), self.mul_into(B2, b),
            self.square_block("Q1", self.value(A2, B2), after_q1), pad,
        )
        a_body = pairs(
            a.inc,
            self.zero(A2), self.copy_add(a, A2), self.mul_into(A2, a),
            self.zero(b), self.zero(cb), self.copy_add(B, cb),
            self.while_decnz(cb, b_body),
        )
        round_body = pairs(
            self.zero(a), self.zero(ca), self.copy_add(B, ca),
            self.while_decnz(ca, a_body),
            *([self.probe_block(B, A2), pad] if self.probe is not None else []),
            B.inc,
        )
        return [B.inc, self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, B, scratch):
        """Rig: halt at the end of the round with bound `probe`."""
        chain = [[scratch.decnz, pairs(self.zero(scratch), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [scratch.decnz, chain]
        return self.lab("P", [pairs(self.zero(scratch), self.copy_add(B, scratch), chain), scratch.inc])


def build(tests: int = 4, probe=None) -> Cuboid:
    Cuboid.tests = tests
    Cuboid.probe = probe
    m = Cuboid()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "one", "kw": {"tests": 1}, "expect_halt": True,
     "note": "only a²+b² required: halts on (3, 4) at bound 4"},
    {"tag": "two", "kw": {"tests": 2}, "expect_halt": True,
     "note": "a²+b² and a²+c² required: halts on (3, 4, 4) at bound 4"},
    {"tag": "probe6", "kw": {"probe": 6}, "expect_halt": True,
     "note": "halts at the end of bound 6: no perfect cuboid with edges ≤ 6"},
]


def trace(budget: int) -> bool:
    """The (a, b, c) each rigged machine halts on must be the triple reference.py predicts."""
    from bb.tme import decode_regs, run_variant
    from reference import search

    ok = True
    for tag, tests in (("one", 1), ("two", 2)):
        _, halted, steps, cells, _ = run_variant(build, f"cuboid_{tag}", budget, tests=tests)
        r = decode_regs(cells, REGS)
        want = search(12, tests)
        got = (r["a"], r["b"], r["c"] if tests > 1 else 0)
        good = halted and got == want
        ok &= good
        print(f"  halt edges [{tag}]: (a,b,c) = {got}, expected {want}, at {steps:,} steps"
              f"  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("cuboid", build, HERE, RIGS, budget=30_000_000_000, trace=trace)
