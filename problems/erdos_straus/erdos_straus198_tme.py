#!/usr/bin/python3
"""Erdős–Straus conjecture in 198 states: the multiplication-free search without flags.

Registers n cx Dn D NX N A R r s (reference.py's algorithm):

    round:  n += 1; cx := n, Dn := n (one copy); D := 0; NX := 0
            while cx ≠ 0:                                  # x = 1 … n
                NX += n                                    # NX = nx
                D += 4; four times: if Dn ≠ 0: Dn −= 1, D −= 1   # D = 4x − n once positive, else 0
                if D ≠ 0:                                  # x > n/4
                    R := NX; N := NX; A := 0
                    P1: loop: R −= D; on underflow A := D − R_old, leave P1; else N += NX
                        (R = 0 exactly: A := D, N += NX)   # first y with A = yD − nx > 0, N = nxy
                    R := NX; R −= A (underflow → no y in range, leave V)
                    Y: loop:                               # y ≤ 2nx/D  ⇔  A ≤ nx
                        r := N; M: r −= A repeatedly, leaving M on underflow
                           -- fell out: A | N: a solution.  cx := 0, D := 0, Dn := 0; leave Y
                        R −= D (underflow → leave Y); A += D; N += NX
            if D ≠ 0 halt                                  # the x loop was exhausted: no solution for n

The subtractions that may underflow (R −= D, R −= A, r −= A) detect the failing decrement inline and
restore the subtrahend from the copy scratch; a solution ends the x loop by zeroing its counter and
marks the round with D = 0 (an exhausted x loop leaves D = 3n > 0), which replaces the found flag.
Compared with the tested 223: no `fl`, no `fd`, the two copies of n at the round start are one
loop, and the six round-start zeroings that the loops make redundant are gone. framework 66 +
decision DAG 132.

    python erdos_straus198_tme.py             # build machines/erdos_straus198_tme.tm
    python erdos_straus198_tme.py --check [N] # rigs: probes at the end of rounds 2 and 3; solutions not recorded halts at n = 2
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "cx", "Dn", "D", "NX", "N", "A", "R", "r", "s"]


class ErdosStraus198(Program):
    probe = None        # None: the real machine; an int N: halt at the end of round n == N (rig)
    never_found = False # rig: do not record solutions, so the verdict halts at the end of round 2

    @subroutine
    def sub_leftover(self, big, small, into):
        """big -= small, small preserved. If big runs out first, `into` += small − old big."""
        s = self.reg("s")
        return [
            self.while_decnz(small, s.inc),
            self.while_decnz(s, [small.inc, [[big.decnz, "continue_loop"], pairs(into.inc, "break_loop")]]),
            self.while_decnz(s, [small.inc, into.inc]),
        ]

    def sub_ff(self, big, small, name):
        """big −= small (small preserved through s); if big < small: small restored, leave `name`."""
        s = self.reg("s")
        return pairs(self.seq_id(self.while_decnz(small, pairs(s.inc, self.if_not_decnz(big, pairs(self.move_add(s, small), "break_" + name))))),
                     self.move_add(s, small))

    @subroutine
    def main(self):
        n, cx, Dn, D, NX, N, A, R, r, s = (self.reg(x) for x in REGS)
        S = self.seq_id
        pad = r.inc   # harmless atom: r is zeroed before every real use

        p1 = S(self.while_decnz(R, pairs(
            R.inc, self.sub_leftover(R, D, A),
            self.lab("a0", [[A.decnz, pairs(A.inc, "break_P1")], S(self.copy_add(NX, N))]), pad)))
        phase1 = pairs(self.lab("P1", [p1, pad]), pad,
                       self.lab("z1", [[A.decnz, pairs(A.inc, "break_z1")], pairs(self.copy_add(D, A), self.copy_add(NX, N))]), pad)

        modloop = S(self.while_decnz(r, pairs(r.inc, self.sub_ff(r, A, "M"))))
        found = pairs(self.zero(cx), self.zero(D), self.zero(Dn), "break_Y") if not self.never_found else pad
        divides = self.lab("M", [modloop, found])
        y_body = pairs(self.zero(r), self.copy_add(N, r), divides, pad,
                       self.sub_ff(R, D, "Y"), self.copy_add(D, A), self.copy_add(NX, N))
        y_loop = self.lab("Y", [S(self.while_decnz(NX, pairs(NX.inc, y_body))), pad])   # NX ≠ 0: runs until a break
        valid_x = pairs(self.zero(R), self.copy_add(NX, R), self.zero(N), self.copy_add(NX, N), self.zero(A), phase1,
                        self.copy_add(NX, R), self.sub_ff(R, A, "V"), y_loop, pad)
        x_body = pairs(self.copy_add(n, NX), *self.incs(D, 4), *([[Dn.decnz, D.decnz]] * 4),
                       [D.decnz, pairs(D.inc, self.lab("V", [valid_x, pad]))])
        x_loop = pairs(self.while_decnz(cx, x_body), [D.decnz, "halt"])
        round_body = pairs(n.inc, self.copy_add(n, cx, Dn), self.zero(D), self.zero(NX), x_loop,
                           *([self.probe_block(n, A), pad] if self.probe is not None else []))
        return [n.inc, self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, n, sc):
        """Rig: halt at the end of round n == probe."""
        chain = [[sc.decnz, pairs(self.zero(sc), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [sc.decnz, chain]
        return self.lab("P", [pairs(self.zero(sc), self.copy_add(n, sc), chain), sc.inc])


def build(probe=None, never_found=False) -> ErdosStraus198:
    ErdosStraus198.probe = probe
    ErdosStraus198.never_found = never_found
    m = ErdosStraus198()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "probe2", "kw": {"probe": 2}, "expect_halt": True, "note": "halts at the end of round n = 2 (4/2 = 1/1 + 1/2 + 1/2 found, no earlier halt)"},
    {"tag": "probe3", "kw": {"probe": 3}, "expect_halt": True, "note": "halts at the end of round n = 3"},
    {"tag": "never_found", "kw": {"never_found": True}, "expect_halt": True, "note": "solutions not recorded: the verdict halts at the end of round n = 2"},
]


def trace(budget: int) -> bool:
    """Along the real run every round must end by a find: at each new round's head the marker D is 0
    (an exhausted x loop would have halted with D = 3n); the probes halt with D = 0 at n = 2, 3 and the
    never-found rig with D = 3n = 6 − 1 (one decrement by the verdict) at n = 2."""
    from bb.nqltm import NqlMachine
    from bb.tme import decode_regs, export, run_variant

    ok = True
    for tag, kw, want in (("probe2", {"probe": 2}, (2, 0)), ("probe3", {"probe": 3}, (3, 0)), ("never_found", {"never_found": True}, (2, 5))):
        _, halted, steps, cells, _ = run_variant(build, f"erdos_straus198_{tag}", budget, **kw)
        rg = decode_regs(cells, REGS)
        good = halted and (rg["n"], rg["D"]) == want
        ok &= good
        print(f"  halt registers [{tag}]: n = {rg['n']}, D = {rg['D']} after {steps:,} steps (want {want})  {'OK' if good else 'MISMATCH'}")
    m = build()
    path = os.path.join(ROOT, "scratch", "tme", "erdos_straus198_trace.tm")
    export(m.tm, path)
    mm = NqlMachine.load(path)
    root, table = mm.names.index("main().0"), mm.table
    tape, head, q, heads = {}, 0, 0, {}
    for _ in range(60_000_000):
        if q == root:
            v = decode_regs(tape, REGS)
            if v["n"] not in heads:
                heads[v["n"]] = (v["D"], v["cx"], v["Dn"])
        row = table[q]
        w, mv, nq = row[:3] if tape.get(head, 0) == 0 else row[3:]
        if w:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += mv
        if nq == -1:
            print("  real machine halted unexpectedly")
            return False
        q = nq
    rounds = {k: v for k, v in heads.items() if k >= 3}
    good = len(rounds) >= 3 and all(v == (0, 0, 0) for v in rounds.values())
    ok &= good
    print(f"  round heads (D, cx, Dn) for n = {sorted(rounds)}: {sorted(set(rounds.values()))} (want all (0, 0, 0): every earlier n found a solution)  {'OK' if good else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    cli("erdos_straus198", build, HERE, RIGS, budget=20_000_000_000, trace=trace)
