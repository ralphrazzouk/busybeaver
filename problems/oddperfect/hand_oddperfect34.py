"""Reproduce the fixed-span 34-state odd-perfect search, preserving the verified 43-state predecessor.

At a proper round entry, the tape is 1^s 0 1^n with s=n, n odd and n>=5. The divisor ring and remainder pointer live inside the same n-cell source span. Trial divisors 2..n-2 subtract d from s when d divides n, saturating at zero. The final test accepts exactly s=1, equivalent to Nat.Perfect n; rejection rebuilds the source and budget for n+2. The 20-step blank boot reaches a synthetic rejected n=3,s=0 configuration and then enters the proper n=5 round. States g2..g19 adapt the anonymous 2016 / Leng Tm25 divisor gadget; the modified rows and the entire search require their own proof, not an assumed transfer from the Goldbach machine.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine
from bb.minimize import write_nql


TABLE = """g11 = 1 R g12 1 R g11
APPEND = 1 R COPY_R 1 L APPEND
g2 = 0 L PUT1 1 R g3
g3 = 0 L BACK 0 L g4
g4 = 0 L ADV 1 L g5
g5 = 0 R g7 0 L g5
g6 = 0 L g8 0 L g7
g7 = 1 R g9 0 L g7
g8 = 0 R g9 0 L g8
g9 = 0 R g10 0 R PUT1
g10 = 1 R g10 0 R g11
g12 = 0 L g14 0 L g13
g13 = 1 L g6 1 L g13
g14 = 0 L g15 1 L g14
g15 = 1 R g4 1 L g18
g18 = 1 R g19 1 L g18
g19 = 1 R g2 1 R g19
ADV = 0 R g19 0 L SUB
SUB = 0 L SL 1 L SUB
SL = 0 R ERASE 1 L SL
ERASE = 0 R CR 0 R SR
SR = 0 R CR 1 R SR
CR = 1 L ADV 1 R CR
BACK = 0 L FINAL 1 L BACK
FINAL = 0 R FIND 0 L ONE
ONE = 0 R HALT 0 L CLEAR
CLEAR = 0 R FIND 0 L CLEAR
FIND = 0 R FIND 1 L g2
PUT1 = 1 L PUT3 1 R PUT3
PUT3 = 1 L APPEND 1 R g2
COPY = 1 L g9 0 L COPY_L
COPY_L = 0 L APPEND 1 L COPY_L
COPY_R = 0 R RESTORE 1 R COPY_R
RESTORE = 1 L COPY 1 R RESTORE
"""


def build() -> NqlMachine:
    rows = [line.split() for line in TABLE.splitlines()]
    names = [row[0] for row in rows]
    if len(names) != 34 or len(set(names)) != 34:
        raise ValueError("expected 34 distinct states")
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
    out = ROOT / "problems/oddperfect/machines/oddperfect_hand34.tm"
    machine = build()
    write_nql(machine, str(out))
    print(f"wrote {out}: {machine.states} states")
