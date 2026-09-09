#!/usr/bin/python3
"""Weak Collatz conjecture compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py):

    B = 1
    round:  n := start − 1; cn := B
            while cn ≠ 0:                       # n = start … start+B−1
                n += 1; v := n; ck := B
                while ck ≠ 0:                   # k = 1 … B
                    H: subtract 2 from v until 0 or 1 is left, counting halves in h
                         v = 0 left:  v := h            (v was even: v/2)
                         v = 1 left:  v := 6h + 4       (v was odd: 3v+1)
                    if v = n: halt             , a cycle not through 1
            B += 1

Halts iff the 3x+1 map has a cycle other than 1 → 4 → 2 → 1. Starting each orbit at n ≥ 5 is enough: {1, 2, 4} is closed and 3 leaves it at once, so any other cycle contains an element ≥ 5. The parity test and the halving are the same loop, and 3v+1 is read off the half: if v = 2h+1 then 3v+1 = 6h+4, so the map costs one pass over v.

Registers: B n cn ck v t fl s, the halving counter and the comparison scratch are the same register, since the step empties it before the comparison begins.

    python weak_collatz_tme.py                 # build
    python weak_collatz_tme.py --check [N]     # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["B", "n", "cn", "ck", "v", "t", "fl", "s"]   # `t` doubles as the half counter


class WeakCollatz(Program):
    start = 5     # orbits start here; 1, 2 and 4 are rigs that must find the known cycle
    probe = None  # a rig: halt at the end of the round with this bound

    @subroutine
    def collatz_step(self, v, h):
        """v := v/2 if v is even, else 3v+1. One pass: subtract 2 from v until 0 or 1 remains,
        counting halves in h; what remains is the parity."""
        return [self.lab("H", [
            [v.decnz, [[v.decnz, pairs(h.inc, "continue_H")],           # took two: h += 1
                       pairs(self.move_add(h, v, v, v, v, v, v),        # one left: v was odd
                             *self.incs(v, 4), "break_H")]],            #   3v+1 = 6h+4
            self.seq_id(self.move_add(h, v)),                           # none left: v was even
        ])]

    @subroutine
    def main(self):
        B, n, cn, ck, v, t, fl = (self.reg(x) for x in REGS[:7])
        h = t   # the halving counter is empty again before the comparison starts

        # Every path out of the F block leaves t = 0, so the halving counter can share it.
        # The label's atom neighbour is `v.inc` undone by `v.decnz`: v is never 0 in an orbit,
        # so the decrement always succeeds, a failing decnz in the last position would break
        # out of the enclosing loop rather than doing nothing.
        k_body = pairs(
            self.collatz_step(v, h),
            # v = n ?  t := v − n: underflow means v < n, a leftover means v > n, 0 means a cycle
            self.zero(t), self.copy_add(v, t),
            self.sub_flag(t, n, fl),
            self.lab("F", [
                [fl.decnz, pairs(self.zero(fl), "break_F")],
                self.lab("E", [[t.decnz, pairs(self.zero(t), "break_E")], "halt"]),
            ]), v.inc, v.decnz,
        )
        n_body = pairs(
            n.inc,
            self.zero(v), self.copy_add(n, v),
            self.zero(ck), self.copy_add(B, ck),
            self.while_decnz(ck, k_body),
        )
        round_body = pairs(
            self.zero(n), *self.incs(n, self.start - 1),
            self.zero(cn), self.copy_add(B, cn),
            self.while_decnz(cn, n_body),
            *([self.probe_block(B, t), t.inc] if self.probe is not None else []),
            B.inc,
        )
        return [B.inc, self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, B, scratch):
        """Rig: halt at the end of the round with bound `probe`."""
        chain = [[scratch.decnz, pairs(self.zero(scratch), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [scratch.decnz, chain]
        return self.lab("P", [pairs(self.zero(scratch), self.copy_add(B, scratch), chain), scratch.inc])


def build(start: int = 5, probe=None) -> WeakCollatz:
    WeakCollatz.start = start
    WeakCollatz.probe = probe
    m = WeakCollatz()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "from1", "kw": {"start": 1}, "expect_halt": True,
     "note": "orbits from 1: must find the known cycle 1 → 4 → 2 → 1 in three steps"},
    {"tag": "from2", "kw": {"start": 2}, "expect_halt": True,
     "note": "orbits from 2: the same cycle, entered at 2"},
    {"tag": "from4", "kw": {"start": 4}, "expect_halt": True,
     "note": "orbits from 4: the same cycle, entered at 4"},
    {"tag": "probe7", "kw": {"probe": 7}, "expect_halt": True,
     "note": "halts at the end of bound 7: no cycle among orbits from 5..11 within 7 steps"},
]


def trace(budget: int) -> bool:
    """Each rigged machine must halt on the (n, k) reference.py predicts."""
    from bb.tme import decode_regs, run_variant
    from reference import search

    ok = True
    for start in (1, 2, 4):
        _, halted, steps, cells, _ = run_variant(build, f"weak_collatz_from{start}", budget, start=start)
        r = decode_regs(cells, REGS)
        want = search(12, start)
        good = halted and r["n"] == want[0]
        ok &= good
        print(f"  cycle found [from{start}]: n = {r['n']}, expected {want[0]} (k = {want[1]}), "
              f"after {steps:,} steps  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("weak_collatz", build, HERE, RIGS, budget=20_000_000_000, trace=trace)
