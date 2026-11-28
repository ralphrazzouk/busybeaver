"""Reproduce the 31-state search for an odd multiperfect number from the verified 29-state odd-perfect table.

The odd-perfect machine subtracts every odd proper divisor of the odd candidate n from a unary budget with a capacity marker, saturating at zero, and halts when exactly one cell is left. Here the budget wraps instead: when a unit meets an empty budget, F1 fills the whole gap up to the marker and F2, F3 erase two cells, leaving capacity minus one, so the budget always holds (capacity - s) mod capacity for the units s subtracted so far. The judge halts on an empty budget (FINAL/0 undefined) and otherwise refills and resets through SEEK; ONE is no longer needed and its slot holds F1. With capacity n (the marker one cell closer than for odd perfect) the machine halts at the first odd n >= 3 with n | s(n), i.e. n | sigma(n), since s(n) >= 1. The blank boot is the start row g2/0 alone: 35 steps to the clean entry for n = 3 with capacity 3. State indices 0-22 and 24-28 are the 29-state table's; F2 and F3 are appended and are read only on 1.

    python problems/odd_multiperfect/hand_odd_multiperfect31.py     # writes machines/odd_multiperfect_hand31.tm
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "oddperfect" / "machines" / "oddperfect_hand29.tm"
TARGET = HERE / "machines" / "odd_multiperfect_hand31.tm"


def build() -> str:
    rows = {}
    order = []
    for line in SOURCE.read_text(encoding="utf-8").splitlines():
        if line.strip():
            parts = line.split()
            rows[parts[0]] = parts[2:]
            order.append(parts[0])
    if len(order) != 29 or order[0] != "g2" or order[23] != "ONE":
        raise ValueError("unexpected source table")
    rows["g2"][0:3] = ["1", "L", "g4"]                 # boot
    rows["ERASE"][0:3] = ["0", "L", "F1"]              # empty budget: wrap instead of saturating
    rows["FINAL"] = ["0", "R", "HALT", "1", "L", "SEEK"]
    del rows["ONE"]
    rows["F1"] = ["1", "L", "F1", "1", "R", "F2"]
    rows["F2"] = ["0", "R", "F2", "0", "R", "F3"]
    rows["F3"] = ["0", "R", "F3", "0", "R", "SR"]
    order = [("F1" if q == "ONE" else q) for q in order] + ["F2", "F3"]
    return "".join(f"{q} = {' '.join(rows[q])}\n" for q in order)


if __name__ == "__main__":
    TARGET.write_text(build(), encoding="utf-8")
    print(f"wrote {TARGET}")
