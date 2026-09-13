"""Reproduce the 51-state repair of the hand-built Brocard candidate.

The 50-state machine's HD/HE overshoot exits retain a travelling hole. RECOVER_Q fills Q first, then the existing NA walk restores that hole before multiplication. The original 50-state table is retained unchanged, together with its Lean-proved bad reset.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.minimize import write_nql
from bb.nqltm import NqlMachine


def build() -> NqlMachine:
    original = NqlMachine.load(str(ROOT / "problems/brocard/machines/brocard_hand50.tm"))
    if original.states != 50 or "RECOVER_Q" in original.names:
        raise ValueError("expected the original 50-state table")
    names = original.names + ["RECOVER_Q"]
    table = original.table.copy()
    for name in ("HD", "HE"):
        q = names.index(name)
        old = table[q]
        if old[:3] != (0, -1, names.index("NA")):
            raise ValueError(f"unexpected overshoot row at {name}")
        table[q] = (0, -1, 50, *old[3:])
    table.append((1, -1, names.index("NA"), 1, -1, 50))
    return NqlMachine(names, table)


if __name__ == "__main__":
    out = ROOT / "problems/brocard/machines/brocard_hand51.tm"
    machine = build()
    write_nql(machine, str(out))
    print(f"wrote {out}: {machine.states} states")
