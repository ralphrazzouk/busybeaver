"""Reference algorithm for Fermat's Last Theorem: a^n + b^n = c^n has no solution in positive integers for n ≥ 3 (Wiles 1994; the machine is a placement, not a proof).

The search is by a growing bound B: the exponent n runs over B values from `min_exp` and a, b, c over 1..B, so every tuple is eventually reached. Two things keep it cheap enough for a register machine, and both are in the machine too:

* a^n is computed once per (n, a), not once per (n, a, b, c);
* the c loop stops as soon as c^n exceeds a^n + b^n, since no larger c can help.

    python reference.py [b_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def search(b_max: int, min_exp: int = 3):
    """The first (n, a, b, c) with a^n + b^n = c^n in the enumeration, or None."""
    for B in range(1, b_max + 1):
        for n in range(min_exp, min_exp + B):
            for a in range(1, B + 1):
                PA = a ** n
                for b in range(1, B + 1):
                    PS = PA + b ** n
                    for c in range(1, B + 1):
                        P = c ** n
                        if P == PS:
                            return (n, a, b, c)
                        if P > PS:
                            break
    return None


def covers(b_max: int, min_exp: int = 3) -> set:
    """Every (n, a, b, c) the enumeration reaches, used to check nothing is skipped."""
    seen = set()
    for B in range(1, b_max + 1):
        for n in range(min_exp, min_exp + B):
            for a in range(1, B + 1):
                for b in range(1, B + 1):
                    for c in range(1, B + 1):
                        seen.add((n, a, b, c))
    return seen


if __name__ == "__main__":
    b_max = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    print("min_exp = 1 (a + b = c):  ", search(b_max, 1), " expected (1, 1, 1, 2)")
    print("min_exp = 2 (Pythagoras): ", search(b_max, 2), " expected (2, 3, 4, 5)")
    print(f"min_exp = 3, B ≤ {b_max}:      ", search(b_max, 3), " expected None")
    full = {(n, a, b, c) for n in range(3, 6) for a in range(1, 5) for b in range(1, 5) for c in range(1, 5)}
    print("enumeration covers every tuple with n ≤ 5, a, b, c ≤ 4:", full <= covers(4, 3))
