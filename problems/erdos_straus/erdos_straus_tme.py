#!/usr/bin/python3
"""Erdős–Straus conjecture compiled with TMBuilder (see src/bb/tme.py).

Program (reference.py, multiplication-free):

    n = 1
    round:  n += 1; fd := 0; cx := n; Dn := n; D := 0; NX := 0
            while cx ≠ 0:                                  # x = 1 … n
                NX += n                                    # NX = nx
                D += 4; four times: if Dn ≠ 0: Dn −= 1, D −= 1   # D = 4x − n once positive, else 0
                if D ≠ 0:                                  # x > n/4
                    R := NX; N := NX; A := 0
                    loop: R −= D; on underflow A := D − R_old, leave; else N += NX
                                                           # first y with A = yD − nx > 0, N = nxy
                    R := NX; R −= A (underflow → no y in range)
                    loop:                                  # y ≤ 2nx/D  ⇔  A ≤ nx
                        if A | N: fd := 1, leave
                        R −= D (underflow → leave); A += D; N += NX
                    if fd ≠ 0: leave the x loop
            if fd == 0: halt                               # n has no solution

Registers: n cx Dn D NX N A R r fl fd s. (r doubles as a harmless "atom" register: it is zeroed before every use, so a stray `r.inc` used as a label's neighbour costs nothing.)

    python erdos_straus_tme.py             # build
    python erdos_straus_tme.py --check [N] # rigged checks
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["n", "cx", "Dn", "D", "NX", "N", "A", "R", "r", "fl", "fd", "s"]


class ErdosStraus(Program):
    probe = None        # None: the real machine; an int N: halt at the end of round n == N (rig)
    never_found = False # rig: do not record solutions, so the verdict halts at the end of round 2

    @subroutine
    def sub_leftover(self, big, small, into):
        """big -= small, small preserved. If big runs out first, `into` += small − old big
        (the units of `small` that could not be subtracted, including the one that failed)."""
        s = self.reg("s")
        return [
            self.while_decnz(small, s.inc),
            self.while_decnz(s, [small.inc, [[big.decnz, "continue_loop"], pairs(into.inc, "break_loop")]]),
            self.while_decnz(s, [small.inc, into.inc]),
        ]

    @subroutine
    def main(self):
        n, cx, Dn, D, NX, N, A, R, r, fl, fd = (self.reg(x) for x in REGS[:11])
        pad = r.inc   # harmless atom (r is zeroed before every real use)

        # phase 1: while R ≠ 0: R −= D; the first underflow leaves A > 0 → leave; else N += NX.
        # If R reaches 0 exactly, the next subtraction would underflow with A = D: done after.
        p1 = self.seq_id(self.while_decnz(R, pairs(
            R.inc,
            self.sub_leftover(R, D, A),
            self.lab("a0", [[A.decnz, pairs(A.inc, "break_P1")], self.seq_id(self.copy_add(NX, N))]), pad)))
        phase1 = pairs(
            self.lab("P1", [p1, pad]),
            self.lab("z1", [[A.decnz, pairs(A.inc, "break_z1")], pairs(self.copy_add(D, A), self.copy_add(NX, N))]), pad,
        )

        # divisibility: r := N; r mod A by subtraction; fell out → r == 0 → A | N → fd := 1, leave Y
        modloop = self.seq_id(self.while_decnz(r, pairs(
            r.inc,
            self.sub_flag(r, A, fl),
            self.lab("fm", [[fl.decnz, pairs(self.zero(fl), "break_M")], A.inc]), A.decnz)))
        divides = self.lab("M", [modloop, pairs(pad if self.never_found else fd.inc, "break_Y")])

        y_body = pairs(
            self.zero(r), self.copy_add(N, r),
            divides, pad,
            self.sub_flag(R, D, fl),
            self.lab("fr", [[fl.decnz, pairs(self.zero(fl), "break_Y")], A.inc]), A.decnz,
            self.copy_add(D, A), self.copy_add(NX, N),
        )
        # Y: the y loop runs until a break (NX ≠ 0 always, so `while NX` is an infinite loop)
        y_loop = self.lab("Y", [self.seq_id(self.while_decnz(NX, pairs(NX.inc, y_body))), pad])

        valid_x = pairs(
            self.zero(R), self.copy_add(NX, R), self.zero(N), self.copy_add(NX, N), self.zero(A),
            phase1,
            # phase 2 bound: R := NX − A (underflow → no y in range, skip the y loop)
            self.zero(R), self.copy_add(NX, R),
            self.sub_flag(R, A, fl),
            self.lab("fb", [[fl.decnz, pairs(self.zero(fl), "break_V")], NX.inc]), NX.decnz,
            y_loop,
        )
        x_body = pairs(
            self.copy_add(n, NX),
            *self.incs(D, 4), *([[Dn.decnz, D.decnz]] * 4),
            [D.decnz, pairs(D.inc, self.lab("V", [valid_x, pad]))],
            [fd.decnz, pairs(fd.inc, "break_loop")],
        )
        verdict = (self.lab("F", [[fd.decnz, pairs(self.zero(fd), "break_F")], "halt"]) if self.probe is None
                   else self.probe_block(n, fd))
        round_body = pairs(
            n.inc,
            self.zero(cx), self.copy_add(n, cx),
            self.zero(Dn), self.copy_add(n, Dn),
            self.zero(D), self.zero(NX),
            self.while_decnz(cx, x_body),
            verdict, pad,
        )
        return [n.inc, self.lab("round", [round_body, "continue_round"])]

    def probe_block(self, n, fd):
        """Rig: halt at the end of round n == probe (fd, which is 1 for every n with a solution,
        is zeroed first and used as the counter)."""
        chain = [[fd.decnz, pairs(self.zero(fd), "break_P")], "halt"]
        for _ in range(self.probe):
            chain = [fd.decnz, chain]
        return self.lab("P", [pairs(self.zero(fd), self.copy_add(n, fd), chain), fd.inc])


def build(probe=None, never_found=False) -> ErdosStraus:
    ErdosStraus.probe = probe
    ErdosStraus.never_found = never_found
    m = ErdosStraus()
    m.build_machine()
    return m


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "probe2", "kw": {"probe": 2}, "expect_halt": True, "note": "halts at the end of round n = 2 (4/2 = 1/1 + 1/2 + 1/2 found, no earlier halt)"},
    {"tag": "probe3", "kw": {"probe": 3}, "expect_halt": True, "note": "halts at the end of round n = 3"},
    {"tag": "never_found", "kw": {"never_found": True}, "expect_halt": True, "note": "solutions not recorded: the verdict halts at the end of round n = 2"},
]


def trace(budget: int) -> bool:
    """Decode the registers along the real run: every completed round n must have found a
    solution (fd = 1 at its end), as reference.has_solution predicts; report how far it got."""
    from bb.nqltm import NqlMachine
    from bb.tme import decode_regs, export
    from reference import has_solution

    m = build()
    path = os.path.join(ROOT, "scratch", "tme", "erdos_straus_real.tm")
    export(m.tm, path)
    mm = NqlMachine.load(path)
    table, names = mm.table, mm.names
    tape: dict = {}
    head = q = 0
    last = None
    n_seen = 1
    found: dict = {}
    for _ in range(budget):
        name = names[q]
        if name != last and not name[0].isdigit():
            r = decode_regs(tape, REGS)
            if r["s"] == 0:
                if r["n"] > n_seen:
                    n_seen = r["n"]
                if r["fd"] == 1:
                    found[n_seen] = True
        last = name
        w0, d0, n0, w1, d1, n1 = table[q]
        w, d, nq = (w0, d0, n0) if tape.get(head, 0) == 0 else (w1, d1, n1)
        if w:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += d
        if nq == -1:
            print("  real machine halted unexpectedly")
            return False
        q = nq
    ok = all(found.get(n, False) for n in range(2, n_seen)) and all(has_solution(n) for n in range(2, n_seen))
    print(f"  register trace: rounds n = 2..{n_seen - 1} completed, each with a solution found: {ok}")
    return ok

if __name__ == "__main__":
    cli("erdos_straus", build, HERE, RIGS, budget=300_000_000, trace=trace)
