"""Reproduce the 30-state odd almost-perfect search from the verified 29-state odd-perfect table.

The odd-perfect machine keeps the odd candidate n on an even physical span M = n + 1 with a unary budget of capacity M, subtracts every odd proper divisor with saturation, and halts exactly when one cell is left. Moving the capacity marker one cell closer makes the capacity M - 1 = n, so the same 29 steady-state rows halt exactly when the proper divisors of an odd n sum to n - 1, that is sigma(n) = 2n - 1: an almost-perfect number. The refill and the marker reset preserve the offset. Only the blank boot changes: the start row g2/0 enters a new state X, read once on each symbol, and the 36-step boot ends at the clean entry for n = 3 with capacity 3. The search starts at 3, so the almost-perfect number 1 is excluded; every other known almost-perfect number is a power of 2, and whether an odd one exists is open.

    python problems/almost_perfect/hand_almost_perfect30.py      # writes machines/almost_perfect_hand30.tm
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "oddperfect" / "machines" / "oddperfect_hand29.tm"
TARGET = HERE / "machines" / "almost_perfect_hand30.tm"


def build() -> str:
    rows = [line.split() for line in SOURCE.read_text(encoding="utf-8").splitlines() if line.strip()]
    if [r[0] for r in rows][:1] != ["g2"] or len(rows) != 29:
        raise ValueError("unexpected source table")
    out = []
    for r in rows:
        if r[0] == "g2":
            if r[2:5] != ["1", "R", "FILL"]:
                raise ValueError("unexpected g2/0 boot row")
            r = r[:2] + ["1", "L", "X"] + r[5:]
        out.append(" ".join(r))
    out.append("X = 1 R NEWMARK 0 R g9")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    TARGET.write_text(build(), encoding="utf-8")
    print(f"wrote {TARGET}")
