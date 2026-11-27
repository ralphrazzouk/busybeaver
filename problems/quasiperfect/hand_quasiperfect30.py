"""Reproduce the 30-state quasiperfect search from the verified 29-state odd-perfect table.

The odd-perfect machine keeps the odd candidate n on an even physical span M = n + 1 and a unary budget whose capacity marker sits beyond it; it subtracts every odd proper divisor from the budget with saturation and halts exactly when one cell is left. With capacity M the budget is n + 1 and the halt means the proper divisors sum to n (perfect). Moving the capacity marker one cell further out makes the capacity M + 1, so the same 29 steady-state rows halt exactly when the proper divisors of an odd n sum to n + 1, that is sigma(n) = 2n + 1: a quasiperfect number. The refill and the marker reset preserve the offset from round to round. Only the blank boot changes: the start row g2/0 now enters a new state X, whose 0-row joins the old boot at FINAL; the 45-step boot ends at the clean entry for n = 3 with capacity 5. X's 1-row is never read. Every quasiperfect number is odd (Cattaneo 1951), so the odd-only search is complete.

    python problems/quasiperfect/hand_quasiperfect30.py      # writes machines/quasiperfect_hand30.tm
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "oddperfect" / "machines" / "oddperfect_hand29.tm"
TARGET = HERE / "machines" / "quasiperfect_hand30.tm"


def build() -> str:
    rows = [line.split() for line in SOURCE.read_text(encoding="utf-8").splitlines() if line.strip()]
    if [r[0] for r in rows][:1] != ["g2"] or len(rows) != 29:
        raise ValueError("unexpected source table")
    out = []
    for r in rows:
        if r[0] == "g2":
            if r[2:5] != ["1", "R", "FILL"]:
                raise ValueError("unexpected g2/0 boot row")
            r = r[:2] + ["1", "R", "X"] + r[5:]
        out.append(" ".join(r))
    out.append("X = 0 R FINAL 0 R FINAL")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    TARGET.write_text(build(), encoding="utf-8")
    print(f"wrote {TARGET}")
