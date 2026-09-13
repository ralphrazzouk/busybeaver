"""Reproduce the 30-state, odd-divisor, copy-free odd-perfect search.

An even physical span M represents the odd candidate n=M-1. Clean tape is 1 0^(M-B+1) 1^B 0 1^M, with initial budget B=M and a capacity marker to its left. The in-place divisor ring visits odd proper divisors starting at 1, subtracting them from B with saturation. The final residual equals one exactly for a perfect candidate. On rejection the capacity marker lets the machine refill the spent budget without copying the source; the span, capacity, and budget increase by two. The entire blank boot is in the table: start g2, reach a rejected span-two configuration at step 19 and the proper candidate-three entry at step 40. The arithmetic core adapts the anonymous 2016 / Leng Tm25 divisor gadget; correctness must concern this actual table, not an assumed transfer from a different machine.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine
from bb.minimize import write_nql


TABLE = """g2 = 1 R FILL 1 R g3
g3 = 0 L BACK 0 L g4
g4 = 0 L ADV 1 L g8
g6 = 0 L g8 0 L g7
g7 = 1 R g9 0 L g7
g8 = 0 R g9 0 L g8
g9 = 0 R g10 0 R RIGHT
g10 = 1 R g10 0 R g11
g11 = 1 R g12 1 R g11
g12 = 0 L g14 0 L g13
g13 = 1 L g6 1 L g13
g14 = 0 L g15 1 L g14
g15 = 1 R g4 1 L g18
g18 = 1 R g19 1 L g18
g19 = 1 R NEWMARK 1 R g19
ADV = 0 R g19 0 L SUB
SUB = 0 L SL 1 L SUB
SL = 0 R ERASE 1 L SL
ERASE = 0 R CR 0 R SR
SR = 0 R CR 1 R SR
CR = 1 L ADV 1 R CR
BACK = 0 L FINAL 1 L BACK
FINAL = 1 L FILL 1 L ONE
ONE = 0 R HALT 1 L SEEK
SEEK = 1 L FILL 1 L SEEK
FILL = 1 L FILL 1 L STEP
STEP = 1 L g7 1 R g2
NEWMARK = 1 L BACK_N 1 R g2
RIGHT = 0 R g19 1 R RIGHT
BACK_N = 0 R STEP 1 L BACK_N
"""


def build() -> NqlMachine:
    rows = [line.split() for line in TABLE.splitlines()]
    names = [row[0] for row in rows]
    if len(names) != 30 or len(set(names)) != 30:
        raise ValueError("expected 30 distinct states")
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
    out = ROOT / "problems/oddperfect/machines/oddperfect_hand30.tm"
    machine = build()
    write_nql(machine, str(out))
    print(f"wrote {out}: {machine.states} states")
