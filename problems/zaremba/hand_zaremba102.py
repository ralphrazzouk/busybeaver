"""Standalone hand-built binary Zaremba machine; no TMBuilder or sampled merges.

At a candidate boundary the tape is 1^a 0 1^b 00 1^cap, with a = d - b > 0. Travelling holes copy a and b to the right, leaving two blank cells after the quota. The work pair is x = a, y = b. Each division phase has already accounted for one strict subtraction, initially d - b. A full sweep subtracts the opposite block and spends one of cap - 1 remaining subtractions. Exhausting the dividend during a sweep produces (r, y - r), or its mirror, by filling the old separator and retaining the travelling hole as the new separator. This implicitly performs the first subtraction of the opposite phase. Equality terminates and succeeds exactly when the surviving block has length one. Consequently nonfinal Euclid quotients are <= cap and the final quotient is <= cap + 1.

All arithmetic shrinks the work interval. The quota is nonempty and stays to its left, separated by at least two zeros. Cleanup recognizes two consecutive zeros, clears the work and quota, then either moves the a/b separator left (next b), halts when a is exhausted, or combines the input blocks and starts (a, b) = (d, 1) for the next denominator.

    python problems/zaremba/hand_zaremba.py
    python problems/zaremba/hand_zaremba.py --cap 4 --output /path/to/cap4.tm
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

from bb.nqltm import NqlMachine

if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from packing import pack

Transition = tuple[int, str, str | None]
Table = dict[str, tuple[Transition, Transition]]


def transition_table(cap: int = 5) -> tuple[Table, set[tuple[str, int]]]:
    if isinstance(cap, bool) or not isinstance(cap, int):
        raise TypeError("cap must be an integer")
    if cap < 1:
        raise ValueError("cap must be positive")
    rows: dict[str, list[Transition]] = {}
    unused: set[tuple[str, int]] = set()

    def state(name, zero=None, one=None):
        assert name not in rows, name
        row = []
        for symbol, entry in enumerate((zero, one)):
            if entry is None:
                # A total table without extra trap states. Tests reject these edges explicitly.
                unused.add((name, symbol))
                entry = (symbol, "R", name)
            row.append(entry)
        rows[name] = row

    def scan(name, direction, target, write=0, turn=None):
        state(name, (write, turn or direction, target), (1, direction, name))

    # Blank bootstrap and quota allocation. Candidate entries are InitBackA on 0.
    state("Boot", (1, "R", "BootGap"))
    state("BootGap", (0, "R", "BootB"))
    state("BootB", (1, "R", "PrepareB"))
    scan("PrepareA", "R", "PrepareB")
    scan("PrepareB", "R", "InitGap")
    state("InitGap", (0, "R", "InitQ0"))
    for i in range(cap):
        state(f"InitQ{i}", (1, "R", f"InitQ{i + 1}" if i + 1 < cap else "InitTurn"))
    state("InitTurn", (0, "L", "InitBackQ"))
    scan("InitBackQ", "L", "InitBackGap")
    state("InitBackGap", (0, "L", "InitBackB"))
    scan("InitBackB", "L", "InitBackA")
    scan("InitBackA", "L", "CopyA", turn="R")

    # Copy a using a moving hole, then b; no arithmetic interpretation is delegated to Python.
    state("CopyA", (0, "R", "CopyB"), (0, "R", "CAa"))
    scan("CAa", "R", "CAb")
    scan("CAb", "R", "CAgap1")
    state("CAgap1", (0, "R", "CAq"))
    scan("CAq", "R", "CAgap2")
    state("CAgap2", (0, "R", "CAappend"))
    scan("CAappend", "R", "CAbackX", write=1, turn="L")
    scan("CAbackX", "L", "CAbackGap2")
    state("CAbackGap2", (0, "L", "CAbackQ"))
    scan("CAbackQ", "L", "CAbackGap1")
    state("CAbackGap1", (0, "L", "CAbackB"))
    scan("CAbackB", "L", "CAhole")
    scan("CAhole", "L", "CopyA", write=1, turn="R")

    state("CopyB", (0, "R", "CBdoneGap"), (0, "R", "CBb"))
    scan("CBb", "R", "CBgap1")
    state("CBgap1", (0, "R", "CBq"))
    scan("CBq", "R", "CBgap2")
    state("CBgap2", (0, "R", "CBx"))
    scan("CBx", "R", "CBappend")
    scan("CBappend", "R", "CBbackY", write=1, turn="L")
    scan("CBbackY", "L", "CBbackX")
    scan("CBbackX", "L", "CBbackGap2")
    state("CBbackGap2", (0, "L", "CBbackQ"))
    scan("CBbackQ", "L", "CBbackGap1")
    state("CBbackGap1", (0, "L", "CBhole"))
    scan("CBhole", "L", "CopyB", write=1, turn="R")
    state("CBdoneGap", (0, "R", "CBdoneQ"))
    scan("CBdoneQ", "R", "ReturnL")

    # Mirrored division kernels. A marked divisor cell is the only hole inside a block.
    for side, outward, inward, other in (("L", "L", "R", "R"), ("R", "R", "L", "L")):
        full = "FullLBackY" if side == "L" else "FullRFindQ"
        state(f"{side}mark", (0, "L", full), (0, outward, f"{side}prefix"))
        scan(f"{side}prefix", outward, f"{side}edge")
        scan(f"{side}edge", outward, f"{side}erase", turn=inward)
        state(f"{side}erase", one=(0, inward, f"{side}check"))
        state(f"{side}check", (1, inward, f"{side}finish"), (1, inward, f"{side}returnDividend"))
        scan(f"{side}returnDividend", inward, f"{side}returnDivisor")
        scan(f"{side}returnDivisor", inward, f"{side}mark", write=1)
        scan(f"{side}finish", inward, f"{side}split")
        split_next = "ResetRSeparator" if side == "L" else "ResetLWalkX"
        state(f"{side}split", (0, outward, f"{side}terminalSep"), (1, "L", split_next))
        state(f"{side}terminalSep", (0, outward, f"{side}terminalOne"))
        state(f"{side}terminalOne", one=(1, outward, f"{side}terminalCheck"))
        if side == "L":
            state("LterminalCheck", (0, "R", "SuccessErase"), (1, "R", "FailToEnd"))
        else:
            state("RterminalCheck", (0, "L", "SuccessErase"), (1, "R", "FailToEnd"))

    scan("FullLBackY", "L", "FullLBackX")
    scan("FullLBackX", "L", "FullLFindQ")
    for side in ("L", "R"):
        state(f"Full{side}FindQ", (0, "L", f"Full{side}FindQ"), (1, "L", f"Full{side}CheckQ"))
        state(f"Full{side}CheckQ", (0, "R", "FailAtQ"), (1, "R", f"Full{side}EraseQ"))
        state(f"Full{side}EraseQ", one=(0, "R", f"Return{side}"))
        state(f"Return{side}", (0, "R", f"Return{side}"), (1, "R", f"Enter{side}"))
        scan(f"Enter{side}", "R", f"{side}mark", turn="R" if side == "L" else "L")
        scan(f"Reset{side}WalkX", "L", f"Reset{side}FindQ")
        state(f"Reset{side}FindQ", (0, "L", f"Reset{side}FindQ"), (1, "L", f"Reset{side}BackQ"))
        scan(f"Reset{side}BackQ", "L", f"Reset{side}Q0", turn="R")
        for i in range(cap):
            nxt = f"Reset{side}Q{i + 1}" if i + 1 < cap else f"Return{side}"
            state(f"Reset{side}Q{i}", (1, "R", nxt), (1, "R", nxt))
    state("ResetRSeparator", (0, "L", "ResetRWalkX"))

    # Failure from the quota scans to the work's right end before the common cleanup.
    state("FailAtQ", one=(1, "R", "FailGoGap"))
    state("FailGoGap", (0, "R", "FailGoGap"), (1, "R", "FailToEnd"))
    scan("FailToEnd", "R", "FailEndGap")
    state("FailEndGap", (0, "L", "FailErase"), (1, "R", "FailToEnd"))
    for outcome in ("Fail", "Success"):
        state(f"{outcome}Erase", (0, "L", f"{outcome}EraseGap"), (0, "L", f"{outcome}Erase"))
        state(f"{outcome}EraseGap", (0, "L", f"{outcome}FindQ"), (0, "L", f"{outcome}Erase"))
        state(f"{outcome}FindQ", (0, "L", f"{outcome}FindQ"), (0, "L", f"{outcome}ClearQ"))
        state(f"{outcome}ClearQ", (0, "L", f"{outcome}EnumGap"), (0, "L", f"{outcome}ClearQ"))
        state(f"{outcome}EnumGap", (0, "L", f"{outcome}BackB"))
    scan("FailBackB", "L", "NextEraseA", write=1)
    state("NextEraseA", one=(0, "L", "NextCheck"))
    state("NextCheck", (0, "R", None), (1, "R", "PrepareA"))
    scan("SuccessBackB", "L", "SuccessEndB", write=1, turn="R")
    scan("SuccessEndB", "R", "SuccessSeparate", write=1, turn="L")
    state("SuccessSeparate", one=(0, "L", "PrepareA"))

    names = set(rows)
    assert all(t is None or t in names for row in rows.values() for _, _, t in row)
    return {name: tuple(row) for name, row in rows.items()}, unused


@lru_cache(maxsize=None, typed=True)
def packed_table(cap: int = 5):
    """Pack only statically specified read domains; return the table and renaming certificate."""
    rows, unused = transition_table(cap)
    return pack(rows, unused)


def build(cap: int = 5, *, compact: bool = True) -> NqlMachine:
    rows, _ = packed_table(cap) if compact else transition_table(cap)
    names = list(rows)
    index = {name: i for i, name in enumerate(names)}
    table = [tuple(v for w, direction, target in row for v in (w, 1 if direction == "R" else -1, -1 if target is None else index[target])) for row in rows.values()]
    return NqlMachine(names, table)


def machine_text(machine: NqlMachine) -> str:
    lines = []
    for name, row in zip(machine.names, machine.table):
        parts = []
        for w, direction, target in (row[:3], row[3:]):
            parts.extend((str(w), "R" if direction == 1 else "L", "HALT" if target == -1 else machine.names[target]))
        lines.append(f"{name} = {' '.join(parts)}\n")
    return "".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cap", type=int, default=5)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--raw", action="store_true", help="emit the unpacked design (117 states at cap 5); requires --output")
    args = parser.parse_args()
    if args.raw and args.output is None:
        parser.error("--raw requires --output to preserve the packed artifact")
    machine = build(args.cap, compact=not args.raw)
    output = args.output or Path(__file__).with_name("machines") / ("zaremba_hand102.tm" if args.cap == 5 else f"zaremba_hand102_cap{args.cap}.tm")
    output.write_text(machine_text(machine), encoding="utf-8", newline="\n")
    print(f"{output}: {machine.states} states, 2 symbols (archived 102-state design)")


if __name__ == "__main__":
    main()
