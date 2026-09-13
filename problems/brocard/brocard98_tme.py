#!/usr/bin/python3
"""Brocard's problem in 98 states: fourth-hit halt, flag-free square test, `w` as the multiplication scratch.

Program (tested against reference.py's search; `hits` = 3 is the real machine):

    n = 1; f = 1; h = 3                      # h: known solutions still to pass (n = 4, 5, 7)
    round:  r := f + 1; w := 0
            T: while r ≠ 0:                  # the loop's own decnz takes 1 from r ...
                   while w ≠ 0:             # ... and this takes w more: 2k − 1 in iteration k
                       w -= 1
                       if r == 0: w := s + w (restore); leave T      # r < w + 1: not a square
                       r -= 1; s += 1
                   w := s (move); w += 2     # w restored and advanced by two
               -- fell out: r == 0 exactly, f + 1 = 1 + 3 + ... + (2k−1) = k² is a square
               if h == 0: halt else h -= 1
            n += 1; w := 0
            f *= n                            # using w as the scratch copy of f

Halts iff a fourth n with n! + 1 a perfect square exists, i.e. iff Brocard's problem fails
(exactly three solutions, n = 4, 5, 7, are known; every n in 8 .. 10^9 has been excluded). The
machine tests every n ≥ 1 and consumes the three known solutions with the counter h, so the halt
condition is "the (h+1)-th solution". Registers: n f h r w s.

Why 98 and not the verified 114: no skip register k (7 incs + 1 dec + 2 selector states) in
favour of h (3 incs + 1 dec + 2 selector states); the square test's underflow flag fl and its
separate multiplication scratch s2 are gone; `w` doubles as the multiplication scratch (it is
dead after the test and zeroed before the product is rebuilt); and the outer loop's decrement of
r is used as the "+1" of each odd number instead of being undone, so w starts at 0 and the body
needs no `r.inc`.

    python brocard98_tme.py             # build machines/brocard98_tme.tm
    python brocard98_tme.py --check [N] # rigged checks (hits = 0, 1, 2 halt at n = 4, 5, 7)
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "f", "h", "r", "w", "s"]


class Brocard98(Program):
    hits = 3   # halt on the (hits + 1)-th solution; 3 is the real machine, 0 / 1 / 2 are rigs

    @subroutine
    def mul_into(self, f, n):
        """f *= n with `w` as the moved copy of f (`copy_add` uses `s`, so `w` is free)."""
        w = self.reg("w")
        return [self.while_decnz(f, w.inc), self.while_decnz(w, self.copy_add(n, f))]

    @subroutine
    def main(self):
        n, f, h, r, w, s = (self.reg(x) for x in REGS)
        # r -= w with the underflow check inline: `if_not_decnz(r, X)` is `[[r.decnz, break_fn], X]`,
        # so X (restore w, leave T) runs only when r was already 0, and the success path continues
        # to `s.inc`. On leaving T this way r = 0 and s = 0 (moved back into w); w is dirty and is
        # zeroed before the multiplication. The outer loop's decnz is the odd number's "+1".
        step = self.while_decnz(w, [self.if_not_decnz(r, pairs(self.move_add(s, w), "break_T")), s.inc])
        wl = self.seq_id(self.while_decnz(r, pairs(step, self.move_add(s, w), w.inc, w.inc)))
        test = self.lab("T", [wl, self.lab("H", [[h.decnz, "break_H"], "halt"])])
        round_body = pairs(
            self.copy_add(f, r), r.inc, test,
            n.inc,
            self.zero(w),
            self.mul_into(f, n),
        )
        return [n.inc, f.inc, *self.incs(h, self.hits), self.lab("round", [round_body, "continue_round"])]


def build(hits: int = 3) -> Brocard98:
    Brocard98.hits = hits
    m = Brocard98()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "hit1", "kw": {"hits": 0}, "expect_halt": True, "note": "halt on the first solution: n = 4, 4! + 1 = 25"},
    {"tag": "hit2", "kw": {"hits": 1}, "expect_halt": True, "note": "halt on the second solution: n = 5, 5! + 1 = 121"},
    {"tag": "hit3", "kw": {"hits": 2}, "expect_halt": True, "note": "halt on the third solution: n = 7, 7! + 1 = 5041 = 71²"},
]


def _run(kw: dict, budget: int):
    from bb import native
    from bb.tme import decode_regs, export

    m = build(**kw)
    path = os.path.join(ROOT, "scratch", "tme", f"brocard98_{'_'.join(f'{k}{v}' for k, v in kw.items()) or 'real'}.tm")
    export(m.tm, path)
    halted, steps, cells, _ = native.run(path, budget, timeout=3600)
    return halted, steps, decode_regs(cells, REGS) if halted else None


def trace(budget: int) -> bool:
    """At each rigged halt the registers must show the predicted n and f = n!, with h exhausted."""
    import math

    ok = True
    for kw, want_n in [({"hits": 0}, 4), ({"hits": 1}, 5), ({"hits": 2}, 7)]:
        halted, steps, regs = _run(kw, budget)
        good = halted and regs["n"] == want_n and regs["f"] == math.factorial(want_n) and regs["h"] == 0
        ok &= good
        print(f"  halt registers [hits={kw['hits']}]: {regs} at {steps:,} (want n = {want_n}, f = {want_n}!)  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("brocard98", build, HERE, RIGS, budget=30_000_000_000, trace=trace)
