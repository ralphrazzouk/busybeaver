#!/usr/bin/python3
"""Markov uniqueness machine compiled with TMBuilder (see src/bb/tme.py for the compiler notes).

Program: the shrink-only form (program2.py), with the round loop rotated so the round-end bookkeeping runs first and uses the old z:

    z = 1; d0 = 0
    round:  c := 3z_old (= 3z_new − 3); d0 += 2z_old − 2 (= 2z_new − 4); hr := 2; d := d0;
            e0 := c + 1 (= 3xz − 2 at x = 1); z += 1
      x:    g := d; e := e0 − 1
            while g ≠ 0:  g −= e  (if g < e: leave the y block, no hit);  e −= 2
            (fell out: g reached 0 by subtraction) hit: if hr == 0 halt else hr −= 1
            d −= c  (if d < c: round end);  c −= 2;  e0 += 3z

Halts iff some z is the maximum of three (hence four) ordered Markov solutions, i.e. iff the uniqueness conjecture is false (DESIGN.md §1a, §8). Ten registers.

    python markov_tme.py                 # build: prints state counts, writes machines/markov_tme.tm
    python markov_tme.py --check [N]     # rigged hit budgets + register trace against program2.py
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.tme import Program, cli, decode_regs, export, pairs, subroutine  # noqa: E402

REGS = ["z", "d0", "d", "c", "e0", "g", "e", "hr", "f", "s"]


class Markov(Program):
    hits_allowed = 2   # per-round hit budget; the real machine halts on the third hit at one z

    @subroutine
    def main(self):
        z, d0, d, c, e0, g, e, hr, f = (self.reg(n) for n in REGS[:-1])

        # y block: while g ≠ 0: (restore g) g −= e; on underflow zero f and leave Y; e −= 2.
        # Falling out of the while (g reached 0 by subtraction) is a hit.
        w = self.seq_id(self.while_decnz(g, pairs(
            g.inc,
            self.sub_flag(g, e, f),
            self.lab("fl", [[f.decnz, pairs(self.zero(f), "break_Y")], e.decnz]), e.decnz)))
        y_block = self.lab("Y", [w, self.lab("hit", [[hr.decnz, "break_hit"], "halt"])])

        # x step: d −= c, round end if d < c; c −= 2
        x_step = pairs(self.sub_flag(d, c, f),
                       self.lab("fl2", [[f.decnz, pairs(self.zero(f), "break_xl")], c.decnz]), c.decnz)

        # g is 0 whenever the y block exits (a hit needs g = 0; a failed subtraction consumes g),
        # d is 0 whenever the x-loop exits. e0 is kept at 3xz − 2 so e := e0 − 1 ends in an atom
        # for the y-block label to pair with.
        x_body = pairs(
            self.copy_add(d, g),
            self.zero(e), self.copy_add(e0, e), e.decnz,
            y_block,
            x_step,
            self.copy_add(z, e0, e0, e0),
        )

        round_body = pairs(
            self.zero(c), self.copy_add(z, c, c, c),
            self.copy_add(z, d0, d0), self.dec_by(d0, 2),
            self.zero(hr), *self.incs(hr, self.hits_allowed),
            self.copy_add(d0, d),
            self.zero(e0), self.copy_add(c, e0), e0.inc,
            z.inc,
            self.lab("xl", [x_body, "continue_xl"]),
        )

        return [z.inc, self.lab("round", [round_body, "continue_round"])]


def build(hits_allowed: int = 2) -> Markov:
    Markov.hits_allowed = hits_allowed
    m = Markov()
    m.build_machine()
    return m


def trace(budget: int) -> bool:
    """Decode the register file along the real machine's run and compare hits per z and d0 per
    round with program2.py."""
    from bb.nqltm import NqlMachine
    from program2 import run as ref_run

    m = build(2)
    hit_block = next(sq for sq in m.sequences if sq.name and "halt" in sq.seq)
    hit_state = m.sequences[hit_block.seq[0]].name      # the (hr.decnz, break) node that decrements hr
    path = os.path.join(ROOT, "scratch", "tme", "markov_real.tm")
    export(m.tm, path)
    mm = NqlMachine.load(path)
    table, names = mm.table, mm.names
    tape: dict = {}
    head = q = 0
    last = cur_dag = None
    prev_hr = None
    hits: dict = {}
    d0_at: dict = {}
    z_seen = 1
    for _ in range(budget):
        name = names[q]
        if name != last and not name[0].isdigit():
            r = decode_regs(tape, REGS)
            if r["s"] == 0 and r["z"] > z_seen:
                z_seen = r["z"]
                d0_at[z_seen] = r["d0"]
            if prev_hr is not None and r["hr"] == prev_hr - 1 and cur_dag == hit_state:
                hits[z_seen] = hits.get(z_seen, 0) + 1
            prev_hr = r["hr"]
            cur_dag = name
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
    ref_hits: dict = {}
    ref_d0: dict = {}
    for ev in ref_run(z_seen):
        if ev[0] == "hit":
            ref_hits[ev[1]] = ev[2]
        elif ev[0] == "round":
            ref_d0[ev[1]] = ev[2]
    ok = True
    for z in range(2, z_seen):
        if hits.get(z, 0) != ref_hits.get(z, 0) or d0_at.get(z) != ref_d0.get(z):
            ok = False
            print(f"  z={z}: TM hits {hits.get(z, 0)} d0 {d0_at.get(z)} vs program2 hits {ref_hits.get(z, 0)} d0 {ref_d0.get(z)}")
    print(f"  register trace agrees with program2 through z={z_seen - 1}: hits {dict(sorted(hits.items()))}")
    return ok


RIGS = [
    {"tag": "real", "kw": {}, "expect_halt": False, "note": "the machine: no halt within budget"},
    {"tag": "budget0", "kw": {"hits_allowed": 0}, "expect_halt": True, "note": "halts at the first hit, z = 2"},
    {"tag": "budget1", "kw": {"hits_allowed": 1}, "expect_halt": True, "note": "halts at the second hit, z = 5"},
]

if __name__ == "__main__":
    cli("markov", build, HERE, RIGS, budget=200_000_000, trace=trace)
