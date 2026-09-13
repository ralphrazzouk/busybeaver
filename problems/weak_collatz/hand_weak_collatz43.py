"""Reproduce the complete 43-state persistent-counter weak Collatz machine.

A persistent capacity interval replaces the N-to-C copy. Counter consumption precedes comparison; unequal comparisons return directly to the value block. The blank boot reaches n=3 and capacity n in 213 transitions. A round compares the first n-1 positive-time shortcut iterates, then evaluates one uncompared guard step and resets. Completeness requires a nontrivial cycle's period to be at most its maximum minus two, since its elements exclude 1 and 2; it must not be inferred from the older n-comparison bound alone.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine
from bb.minimize import write_nql


TABLE = """OB = 0 R O2 1 L OB
V2 = 0 L OA 0 R V2b
V2b = 0 L E1 1 L V3
V3 = 0 L V3 1 R V3b
V3b = 1 R V4 0 L CI1
V4 = 0 R V4 0 R V2
E1 = 0 L E1 1 R O7
OA = 0 L OA 1 L OB
O2 = 1 R O9 0 R O3
O3 = 0 R O4 1 R O3
O4 = 1 R O5 1 R O4
O5 = 1 L O6 1 R V4
O6 = 0 L O7 1 L O6
O7 = 1 R O2 1 L O7
O9 = 0 L V3b 1 R O9
CI1 = 0 L CI3 1 L CI1
CI3 = 0 L D4 1 L CI3
CI4 = 1 L Q8 0 R CI5
CI5 = 0 R Q7 1 R CI5
Q8 = 0 L Q2 1 L Q8
Q2 = 1 R Q3 1 L Q2
Q3 = 0 R Q5x 0 R Q4
Q4 = 0 R Q6 1 R Q4
Q6 = 1 R Q7 1 R Q6
Q7 = 0 L CI3 0 L Q8
Q5x = 1 R Q6x 1 R Q5x
Q6x = 0 R HALT 1 L D1
D1 = 0 R O5 1 L D1
D4 = 1 L CT 1 L D4
D6 = 0 R CI4 1 R D6
D7 = 0 R O5 1 R D7
NA = 1 R NC 1 R NA
NC = 0 L ND 0 R NC
ND = 0 L ND 1 L NE
NE = 0 R NF 1 L NE
NF = 0 R O5 0 R NG
NG = 0 R NI 1 R NG
NI = 1 L NJ 1 R NI
NJ = 0 L NK 1 L NJ
NK = 1 R NF 1 L NK
CT = 0 R D6 1 L CS
CS = 1 R CE 1 R D7
CE = 0 R NA 0 R CE
"""


def build() -> NqlMachine:
    rows = [line.split() for line in TABLE.splitlines()]
    names = [row[0] for row in rows]
    if len(names) != 43 or len(set(names)) != 43:
        raise ValueError("expected 43 distinct states")
    index = {name: i for i, name in enumerate(names)}
    table = []
    for row in rows:
        if len(row) != 8 or row[1] != "=":
            raise ValueError(f"invalid table row: {row}")
        parsed = []
        for base in (2, 5):
            write, direction, target = row[base:base + 3]
            if write not in ("0", "1") or direction not in ("L", "R"):
                raise ValueError(f"invalid transition: {row}")
            parsed.extend((int(write), -1 if direction == "L" else 1, -1 if target == "HALT" else index[target]))
        table.append(tuple(parsed))
    return NqlMachine(names, table)


if __name__ == "__main__":
    out = ROOT / "problems/weak_collatz/machines/weak_collatz_hand43.tm"
    machine = build()
    write_nql(machine, str(out))
    print(f"wrote {out}: {machine.states} states")
