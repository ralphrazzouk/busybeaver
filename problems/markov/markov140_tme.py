#!/usr/bin/python3
"""Markov uniqueness in 140 states: the shrink-only program (program2.py) without its underflow flag.

Registers z d0 d c e0 g e hr s. The round for z (rotated as in the 156: the bookkeeping runs first
with the old z):

    round:  hr := 2                                  # hit budget: the third hit halts
            c := 3z, e0 := 3z, d0 += 2z, d0 −= 2    # one copy loop; then c = 3z' − 3, e0 = 3z' − 3,
            d := d0 (move; d0 := 0); z += 1          #   d0 = (z'−1)(z'−2) for the new z'
      x:    g := d (move; d := 0)                    # the y-loop moves the units back into d
            e := e0 − 1                              # e_reg = e₁ − 1 with e₁ = 3xz − 3 = B − 3
            Y: while g ≠ 0:                          # the loop's decnz is the first unit of e_k
                   d += 1
                   while e ≠ 0: e −= 1; s += 1; if g == 0: s := 0, leave Y; g −= 1; d += 1
                   e := s (move); e −= 2             # e_k − 1 → e_{k+1} − 1  (e_k ≥ 3 here)
               -- fell out: g reached 0 exactly: a hit.  if hr == 0 halt else hr −= 1
            while c ≠ 0: c −= 1; s += 1; if d == 0: s := 0, leave the x-loop; d −= 1; d0 += 1
            c := s (move); c −= 2                    # d −= c with the units flowing back into d0
            e0 += 3z

Halts iff some z is the maximum of three ordered Markov solutions, i.e. iff the uniqueness
conjecture fails. Compared with the 156: no flag `f` (the failing decrement is detected inline and
the small register restored from `s`), `d` and `d0` are rebuilt by the loops that consume them
instead of being copied (so no `copy_add(d, g)`, `copy_add(d0, d)`), the three round-start copies
of `z` are one loop, `e0` is kept at 3xz − 3 instead of 3xz − 2. framework 61 + decision DAG 79.

    python markov140_tme.py             # build machines/markov140_tme.tm
    python markov140_tme.py --check [N] # rigs: budgets 0 and 1 halt at z = 2 and z = 5; trace vs program2.py
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, pairs, subroutine  # noqa: E402

REGS = ["z", "d0", "d", "c", "e0", "g", "e", "hr", "s"]


class Markov140(Program):
    hits_allowed = 2

    @subroutine
    def main(self):
        z, d0, d, c, e0, g, e, hr, s = (self.reg(n) for n in REGS)
        S = self.seq_id
        ystep = S(self.while_decnz(e, pairs(s.inc, self.if_not_decnz(g, pairs(self.zero(s), "break_Y")), d.inc)))
        yl = S(self.while_decnz(g, pairs(d.inc, ystep, self.move_add(s, e), e.decnz, e.decnz)))
        y_block = self.lab("Y", [yl, [[hr.decnz, "break_Y"], "halt"]])
        xstep = S(self.while_decnz(c, pairs(s.inc, self.if_not_decnz(d, pairs(self.zero(s), "break_xl")), d0.inc)))
        x_step = pairs(xstep, self.move_add(s, c), c.decnz, c.decnz)
        x_body = pairs(self.move_add(d, g), self.zero(e), self.copy_add(e0, e), e.decnz, y_block, x_step,
                       self.copy_add(z, e0, e0, e0))
        round_body = pairs(
            self.zero(hr), *self.incs(hr, self.hits_allowed),
            self.zero(c), self.zero(e0), self.copy_add(z, c, c, c, e0, e0, e0, d0, d0), self.dec_by(d0, 2),
            self.move_add(d0, d),
            z.inc, self.lab("xl", [x_body, "continue_xl"]))
        return [z.inc, self.lab("round", [round_body, "continue_round"])]


def build(hits_allowed: int = 2) -> Markov140:
    Markov140.hits_allowed = hits_allowed
    m = Markov140()
    m.build_machine()
    return m


def trace(budget: int) -> bool:
    """Decode the register file along the real machine's run: hits per z and d0 per round against
    program2.py. The hit node is the `hr.decnz` whose failure halts."""
    from bb.nqltm import NqlMachine
    from bb.tme import decode_regs, export
    from program2 import run as ref_run

    m = build(2)
    hit_block = next(sq for sq in m.sequences if sq.name and "halt" in sq.seq)
    hit_state = m.sequences[hit_block.seq[0]].name
    path = os.path.join(ROOT, "scratch", "tme", "markov140_real.tm")
    export(m.tm, path)
    mm = NqlMachine.load(path)
    table, names = mm.table, mm.names
    tape: dict = {}
    head = q = 0
    last = cur_dag = prev_hr = None
    hits: dict = {}
    d0_at: dict = {}
    z_seen = 1
    for _ in range(budget):
        name = names[q]
        if name != last and not name[0].isdigit():
            r = decode_regs(tape, REGS)
            if r["s"] == 0 and r["z"] > z_seen:
                z_seen = r["z"]
                d0_at[z_seen] = r["d0"] + r["d"]      # d0 has just been moved into d
            if prev_hr is not None and r["hr"] == prev_hr - 1 and cur_dag == hit_state:
                hits[z_seen] = hits.get(z_seen, 0) + 1
            prev_hr = r["hr"]
            cur_dag = name
        last = name
        w0, mv0, n0, w1, mv1, n1 = table[q]
        w, mv, nq = (w0, mv0, n0) if tape.get(head, 0) == 0 else (w1, mv1, n1)
        if w:
            tape[head] = 1
        else:
            tape.pop(head, None)
        head += mv
        if nq == -1:
            print("  real machine halted unexpectedly")
            return False
        q = nq
    ref_hits: dict = {}
    ref_d0: dict = {}
    for ev in ref_run(z_seen):
        if ev[0] == "hit":
            ref_hits[ev[1]] = ev[2]
        elif ev[0] == "round":
            ref_d0[ev[1]] = ev[2]
    ok = True
    for zz in range(2, z_seen):
        if hits.get(zz, 0) != ref_hits.get(zz, 0) or d0_at.get(zz) != ref_d0.get(zz):
            ok = False
            print(f"  z={zz}: TM hits {hits.get(zz, 0)} d0 {d0_at.get(zz)} vs program2 hits {ref_hits.get(zz, 0)} d0 {ref_d0.get(zz)}")
    print(f"  register trace agrees with program2 through z={z_seen - 1}: hits {dict(sorted(hits.items()))}")
    return ok


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "budget0", "kw": {"hits_allowed": 0}, "expect_halt": True, "note": "halts at the first hit, z = 2"},
    {"tag": "budget1", "kw": {"hits_allowed": 1}, "expect_halt": True, "note": "halts at the second hit, z = 5"},
]

if __name__ == "__main__":
    cli("markov140", build, HERE, RIGS, budget=200_000_000, trace=trace)
