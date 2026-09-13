"""Reproduce the 29-state coordinated-routing reduction of the 30-state odd-perfect search.

The divisible exit g15/0 contracts a three-step write/erase excursion into one step. Its freed g4/0 row takes the marker-installation role of STEP/0. The other STEP caller is routed through NEWMARK/1 on a known source one, so STEP can be deleted. The arithmetic, capacity marker, blank entry, and full-reset endpoints are unchanged; these are call-site-specific transformations, not an all-tapes state quotient.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine
from bb.minimize import write_nql


CHANGES = {
    ("g15", 0): (0, -1, "SUB"),
    ("g4", 0): (1, -1, "g7"),
    ("FILL", 1): (1, -1, "g4"),
    ("BACK_N", 0): (0, 1, "NEWMARK"),
}
EXPECTED = {
    ("g15", 0): (1, 1, "g4"),
    ("g4", 0): (0, -1, "ADV"),
    ("FILL", 1): (1, -1, "STEP"),
    ("BACK_N", 0): (0, 1, "STEP"),
}


def build() -> NqlMachine:
    original = NqlMachine.load(str(ROOT / "problems/oddperfect/machines/oddperfect_hand30.tm"))
    if original.states != 30 or original.names[0] != "g2":
        raise ValueError("expected the original 30-state table")
    names = [name for name in original.names if name != "STEP"]
    index = {name: i for i, name in enumerate(names)}
    table = []
    for name, row in zip(original.names, original.table):
        if name == "STEP":
            continue
        parsed = []
        for symbol, base in enumerate((0, 3)):
            write, direction, target_id = row[base:base + 3]
            target = None if target_id == -1 else original.names[target_id]
            key = (name, symbol)
            if key in CHANGES:
                if (write, direction, target) != EXPECTED[key]:
                    raise ValueError(f"unexpected original row: {key}")
                write, direction, target = CHANGES[key]
            parsed.extend((write, direction, -1 if target is None else index[target]))
        table.append(tuple(parsed))
    if len(names) != 29:
        raise ValueError("expected to remove exactly STEP")
    return NqlMachine(names, table)


if __name__ == "__main__":
    out = ROOT / "problems/oddperfect/machines/oddperfect_hand29.tm"
    machine = build()
    write_nql(machine, str(out))
    print(f"wrote {out}: {machine.states} states")
