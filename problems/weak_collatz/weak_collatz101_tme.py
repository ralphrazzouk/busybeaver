#!/usr/bin/python3
"""Weak Collatz conjecture in 101 states: the shortcut map, steps = n, flag-free comparison.

Registers n ck v t s. With T(v) = v/2 for even v and (3v+1)/2 for odd v (the shortcut map), a cycle
of the 3x+1 map other than 1 → 4 → 2 → 1 is a T-cycle other than {1, 2}. Its elements are distinct
positive integers, so its largest element m is at least its length, and the T-orbit of m returns to
m within m steps. The machine therefore runs, for n = 3, 4, 5, …, exactly n steps of T from n and
halts when an iterate equals n; no bound register and no orbit-count register are needed.

    n = 2
    round:  n += 1; v := 0; v := n, ck := n (one copy)
            while ck ≠ 0:
                H: v −= 2 counting halves in t: [v −= 1; [v −= 1: t += 1, again] else v was odd:
                       v := 3t + 2 (t moved into v three times, +2), leave H]; fell out (v = 0): v := t
                compare v with n:  t := v (move)
                   C: while n ≠ 0: n −= 1; s += 1; if t == 0 (v < n) leave C; t −= 1; v += 1
                      -- fell out: t = v − n.  if t ≠ 0 (v > n): v += t + 1 (rebuilt), leave C
                      else halt                                              # T^k(n) = n
                   n := s (move)

Halts iff the 3x+1 map has a cycle on the positive integers other than 1 → 4 → 2 → 1. n = 1 and 2
are excluded (they form the trivial T-cycle) and n ≥ 3 is never on it. Compared with the tested 141:
the shortcut map halves the odd branch (3t + 2 instead of 6t + 4), `steps = n` replaces the bound B
and the two counters cn, ck of the (n, k) enumeration by one counter, and the comparison is
flag-free and rebuilds v instead of copying it. framework 53 + decision DAG 48.

    python weak_collatz101_tme.py             # build machines/weak_collatz101_tme.tm
    python weak_collatz101_tme.py --check [N] # rigs: orbits from 1 or 2 find the trivial cycle at n = 2; probes
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "ck", "v", "t", "s"]


def T(v: int) -> int:
    return v // 2 if v % 2 == 0 else (3 * v + 1) // 2


def search(start: int, n_max: int = 500):
    """The first n ≥ start whose T-orbit returns to n within n steps, as (n, k), or None."""
    for n in range(start, n_max + 1):
        v = n
        for k in range(1, n + 1):
            v = T(v)
            if v == n:
                return n, k
    return None


class WeakCollatz101(Program):
    start = 3     # orbits start here; 1 and 2 are rigs that must find the trivial cycle
    probe = None  # a rig: halt at the end of the round for this n

    @subroutine
    def step(self, v, h):
        """v := T(v). One pass: subtract 2 from v until 0 or 1 remains, counting halves in h; even
        (0 left): v := h; odd (1 left): v := 3h + 2."""
        return [self.lab("H", [
            [v.decnz, [[v.decnz, pairs(h.inc, "continue_H")],
                       pairs(self.move_add(h, v, v, v), v.inc, v.inc, "break_H")]],
            self.seq_id(self.move_add(h, v)),
        ])]

    @subroutine
    def compare(self, v, n, t, s):
        """Halt iff v = n; v and n are rebuilt. `t := v` (moved); C: while n: n −= 1; s += 1; if t == 0
        (v < n) leave C; t −= 1; v += 1. Fell out: t = v − n; if t ≠ 0 (v > n): v += t, leave C; else
        halt. Then n := s (moved)."""
        S = self.seq_id
        cunit = S(self.while_decnz(n, pairs(s.inc, self.if_not_decnz(t, "break_C"), v.inc)))
        C = self.lab("C", [cunit, [[t.decnz, pairs(v.inc, self.move_add(t, v), "break_C")], "halt"]])
        return [pairs(self.move_add(v, t), [C, S(self.move_add(s, n))])]

    @subroutine
    def main(self):
        n, ck, v, t, s = (self.reg(x) for x in REGS)
        k_body = pairs(self.step(v, t), self.compare(v, n, t, s))
        round_body = pairs(n.inc, self.zero(v), self.copy_add(n, v, ck), self.while_decnz(ck, k_body),
                           *([self.probe_block(n, t), v.inc] if self.probe is not None else []))
        return [*self.incs(n, self.start - 1), self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, n, scratch):
        """Rig: halt at the end of the round for n = probe (reached only if no earlier n cycled)."""
        chain = [[scratch.decnz, pairs(self.zero(scratch), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [scratch.decnz, chain]
        return self.lab("P", [pairs(self.copy_add(n, scratch), chain), self.seq_id(self.zero(scratch))])


def build(start: int = 3, probe=None) -> WeakCollatz101:
    WeakCollatz101.start = start
    WeakCollatz101.probe = probe
    m = WeakCollatz101()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "from1", "kw": {"start": 1}, "expect_halt": True, "note": "orbits from 1: 1 → 2 → 1 is not found within 1 step; 2 → 1 → 2 is, at n = 2"},
    {"tag": "from2", "kw": {"start": 2}, "expect_halt": True, "note": "orbits from 2: the trivial T-cycle at n = 2"},
    {"tag": "probe7", "kw": {"probe": 7}, "expect_halt": True, "note": "halts at the end of n = 7: no orbit from 3..7 returned"},
    {"tag": "probe12", "kw": {"probe": 12}, "expect_halt": True, "note": "halts at the end of n = 12"},
]


def trace(budget: int) -> bool:
    """The rigs from 1 and 2 halt inside the comparison at n = 2 (n moved into s, v = 2, one step
    left); the probes halt at the round end with v = T^n(n)."""
    from bb.tme import decode_regs, run_variant

    ok = True
    for start in (1, 2):
        _, halted, steps, cells, _ = run_variant(build, f"weak_collatz101_from{start}", budget, start=start)
        r = decode_regs(cells, REGS)
        want = search(start)
        good = halted and r["s"] == want[0] and r["v"] == want[0] and r["ck"] == want[0] - want[1]
        ok &= good
        print(f"  halt registers [from{start}]: {r} after {steps:,} steps (want n = s = v = {want[0]}, k = {want[1]})  {'OK' if good else 'MISMATCH'}")
    for probe in (7, 12):
        _, halted, steps, cells, _ = run_variant(build, f"weak_collatz101_probe{probe}", budget, probe=probe)
        r = decode_regs(cells, REGS)
        v = probe
        for _ in range(probe):
            v = T(v)
        good = halted and r["n"] == probe and r["v"] == v and r["ck"] == 0
        ok &= good
        print(f"  halt registers [probe{probe}]: {r} after {steps:,} steps (want n = {probe}, v = T^n(n) = {v})  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("weak_collatz101", build, HERE, RIGS, budget=20_000_000_000, trace=trace)
