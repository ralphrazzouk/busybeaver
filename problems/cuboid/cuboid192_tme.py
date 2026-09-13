#!/usr/bin/python3
"""Perfect cuboid problem in 192 states: flag-free square tests, edges counting themselves down.

Registers B a b c A2 B2 C2 r w s s2, a ≥ b ≥ c. The four square tests are the flag-free odd-number
subtraction of the Brocard machine: w = 2k at the test, the loop's own decrement of r is the "+1" of
the odd number, and a failing decrement of r (r < 2k + 1: not a square) is detected inline, leaving
the test block and so skipping the remaining tests without a flag.

    round:  B += 1; a' := B                                  # a = a' + 1 for a' = B−1 … 0
            while a' ≠ 0:  A2 := (a'+1)²; b' := a' + 1      # b = b' + 1 ≤ a
                while b' ≠ 0:  B2 := (b'+1)²
                    Q1: r := A2 + B2, w := 0; while r ≠ 0: [while w: w −= 1; s += 1; if r == 0 leave Q1; r −= 1];
                                                          w := s; w += 2
                        -- fell out: a² + b² is a square.  c' := b' + 1            # c = c' + 1 ≤ b
                        while c' ≠ 0:  C2 := (c'+1)²
                            Q2: a² + c²;  Q3: b² + c²;  Q4: a² + b² + c²;  halt   # a perfect cuboid

Halts iff a perfect cuboid exists (a box with integer edges, face diagonals and space diagonal).
Squares are (x+1)² = (x+1)·(x+1) by repeated addition (dst *= x+1 is dst := dst·x + dst). Compared
with the tested 212: no underflow flag `fl`, no counters ca cb cc (the edges count down and the
ordering a ≥ b ≥ c is free), and the square tests need no `w := 1`. framework 65 + decision DAG 127.

    python cuboid192_tme.py             # build machines/cuboid192_tme.tm
    python cuboid192_tme.py --check [N] # rigs: 1 or 2 of the conditions halt on (4, 3) / (4, 3, 3); a probe at bound 6
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["B", "a", "b", "c", "A2", "B2", "C2", "r", "w", "s", "s2"]


class Cuboid192(Program):
    tests = 4     # conditions required: 4 is the real machine, 1 and 2 are rigs
    probe = None  # a rig: halt at the end of the round with this bound

    @subroutine
    def mul1_into(self, dst, base):
        """dst *= base + 1 (base preserved): dst := dst·base + dst."""
        s2 = self.reg("s2")
        return [self.while_decnz(dst, s2.inc), self.while_decnz(s2, pairs(self.copy_add(base, dst), dst.inc))]

    def square1(self, dst, x):
        """dst := (x + 1)² (dst is dirty on entry)."""
        return pairs(self.zero(dst), self.copy_add(x, dst), dst.inc, self.mul1_into(dst, x))

    def square_block(self, name, regs, then):
        """r := sum of regs (r, w dirty on entry); falls through to `then` iff r is a perfect square,
        else leaves the block, landing after `then`."""
        r, w, s = self.reg("r"), self.reg("w"), self.reg("s")
        S = self.seq_id
        setup = pairs(self.zero(r), self.zero(w), *[self.copy_add(x, r) for x in regs])
        step = S(self.while_decnz(w, pairs(s.inc, self.if_not_decnz(r, pairs(self.move_add(s, w), "break_" + name)))))
        loop = S(self.while_decnz(r, pairs(step, self.move_add(s, w), w.inc, w.inc)))
        return pairs(setup, [self.lab(name, [loop, then]), S(self.zero(w))])

    @subroutine
    def main(self):
        B, a, b, c, A2, B2, C2, r, w, s, s2 = (self.reg(x) for x in REGS)
        S = self.seq_id
        chain = "halt"
        if self.tests >= 4:
            chain = self.square_block("Q4", (A2, B2, C2), chain)
        if self.tests >= 3:
            chain = self.square_block("Q3", (B2, C2), chain)
        if self.tests >= 2:
            chain = self.square_block("Q2", (A2, C2), chain)
        c_body = pairs(self.square1(C2, c), chain)
        after_q1 = "halt" if self.tests <= 1 else pairs(self.copy_add(b, c), c.inc, self.while_decnz(c, c_body))
        b_body = pairs(self.square1(B2, b), self.square_block("Q1", (A2, B2), after_q1))
        a_body = pairs(self.square1(A2, a), self.copy_add(a, b), b.inc, self.while_decnz(b, b_body))
        round_body = pairs(B.inc, self.copy_add(B, a), self.while_decnz(a, a_body),
                           *([self.probe_block(B, r), S(self.zero(r))] if self.probe is not None else []))
        return [self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, B, scratch):
        """Rig: halt at the end of the round with bound `probe`."""
        chain = [[scratch.decnz, pairs(self.zero(scratch), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [scratch.decnz, chain]
        return self.lab("P", [pairs(self.copy_add(B, scratch), chain), scratch.inc])


def build(tests: int = 4, probe=None) -> Cuboid192:
    Cuboid192.tests = tests
    Cuboid192.probe = probe
    m = Cuboid192()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "one", "kw": {"tests": 1}, "expect_halt": True, "note": "only a²+b² required: halts on (4, 3) at bound 4"},
    {"tag": "two", "kw": {"tests": 2}, "expect_halt": True, "note": "a²+b² and a²+c² required: halts on (4, 3, 3) at bound 4"},
    {"tag": "probe6", "kw": {"probe": 6}, "expect_halt": True, "note": "halts at the end of bound 6: no perfect cuboid with edges ≤ 6"},
]


def trace(budget: int) -> bool:
    """The (a, b, c) at the rigged halts (registers hold the edges less one) are the first triples
    satisfying the required conditions in the a ≥ b ≥ c order of the search."""
    from bb.tme import decode_regs, run_variant

    ok = True
    for tag, kw, want in (("one", {"tests": 1}, (4, 3)), ("two", {"tests": 2}, (4, 3, 3))):
        _, halted, steps, cells, _ = run_variant(build, f"cuboid192_{tag}", budget, **kw)
        r = decode_regs(cells, REGS)
        got = (r["a"] + 1, r["b"] + 1, r["c"] + 1)[: len(want)]
        good = halted and got == want and r["B"] == 4
        ok &= good
        print(f"  halt registers [{tag}]: edges {got}, bound {r['B']} after {steps:,} steps (want {want} at bound 4)  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("cuboid192", build, HERE, RIGS, budget=60_000_000_000, trace=trace)
