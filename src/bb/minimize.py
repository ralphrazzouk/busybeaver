"""Exact minimization of a Turing machine's state set.

Two states are equivalent if no sequence of read symbols distinguishes them (write, move and halting behavior), i.e. the standard Moore/Hopcroft partition refinement on the transition table with (write, move) as the output and "halt" as a distinguished sink. Equivalent states can be merged without changing the machine's behavior on any tape, so the result is a smaller machine with the same halting behavior from the blank tape, a free improvement for a placement.

    python -m bb.minimize problems/markov/machines/markov_349.tm [-o out.tm]
"""

from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from bb.nqltm import NqlMachine  # noqa: E402


def minimize_table(rows: list[tuple], k: int) -> tuple[list[int], int]:
    """rows[q] has k entries: (write, move, next), with next=-1 for an explicit HALT, or None for an undefined transition. Returns (block id per state, number of blocks)."""
    n = len(rows)
    # initial partition: by output signature (write, move, halt?) per symbol
    def sig(q, blk):
        out = []
        for e in rows[q]:
            if e is None:
                out.append(None)
            else:
                w, m, nq = e
                out.append((w, m, -1 if nq == -1 else blk[nq]))
        return tuple(out)

    blk = [0] * n
    while True:
        table: dict[tuple, int] = {}
        new = [0] * n
        for q in range(n):
            s = (blk[q], sig(q, blk))
            if s not in table:
                table[s] = len(table)
            new[q] = table[s]
        if len(table) == len(set(blk)):
            return new, len(table)
        blk = new


def minimize_nql(m: NqlMachine) -> NqlMachine:
    rows = []
    for (w0, d0, n0, w1, d1, n1) in m.table:
        rows.append(((w0, d0, n0), (w1, d1, n1)))
    blk, nb = minimize_table(rows, 2)
    # representative per block, keep the start state's block as index 0
    order = sorted(range(nb), key=lambda b: (b != blk[0], b))
    remap = {b: i for i, b in enumerate(order)}
    rep = {}
    for q in range(len(rows)):
        rep.setdefault(blk[q], q)
    names, table = [], []
    for b in order:
        q = rep[b]
        names.append(m.names[q])
        w0, d0, n0, w1, d1, n1 = m.table[q]
        table.append((w0, d0, -1 if n0 == -1 else remap[blk[n0]], w1, d1, -1 if n1 == -1 else remap[blk[n1]]))
    return NqlMachine(names, table)


def write_nql(m: NqlMachine, path: str) -> None:
    with open(path, "w", encoding="utf-8") as f:
        for name, (w0, d0, n0, w1, d1, n1) in zip(m.names, m.table):
            f.write(f"{name} = {w0} {'R' if d0 > 0 else 'L'} {'HALT' if n0 == -1 else m.names[n0]} "
                    f"{w1} {'R' if d1 > 0 else 'L'} {'HALT' if n1 == -1 else m.names[n1]}\n")


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("tm")
    ap.add_argument("-o", "--out")
    a = ap.parse_args(argv)
    m = NqlMachine.load(a.tm)
    mm = minimize_nql(m)
    print(f"{a.tm}: {m.states} -> {mm.states} states")
    if a.out:
        write_nql(mm, a.out)
        print(f"wrote {a.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
