"""Reference algorithm for the perfect cuboid (perfect Euler brick) problem.

Is there a box with integer edges a, b, c whose three face diagonals √(a²+b²), √(a²+c²), √(b²+c²) and space diagonal √(a²+b²+c²) are all integers? None is known; if one exists its smallest edge exceeds 5·10¹¹ (Matson 2021), so the machine will not halt in practice.

Everything is done the way a register machine must: squares by multiplication, and "is this a perfect square" by subtracting consecutive odd numbers, which reaches exactly 0 for a square and undershoots otherwise. The four conditions are tested in order and the search moves on at the first failure; the a²+b² test only depends on (a, b), so it is hoisted out of the c loop.

    python reference.py [b_max]
"""

from __future__ import annotations

import math
import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def is_square(v: int) -> bool:
    """v is a perfect square, by subtracting 1, 3, 5, …, which is what the machine does."""
    r, w = v, 1
    while True:
        if r == 0:
            return True
        if r < w:
            return False
        r -= w
        w += 2


def search(b_max: int, tests: int = 4):
    """First (a, b, c) whose first `tests` conditions all hold, in the machine's enumeration.

    The conditions in order are a²+b², a²+c², b²+c², a²+b²+c² being perfect squares; `tests`
    below 4 is a rig with small known answers.
    """
    for B in range(1, b_max + 1):
        for a in range(1, B + 1):
            A2 = a * a
            for b in range(1, B + 1):
                B2 = b * b
                if not is_square(A2 + B2):
                    continue
                if tests == 1:
                    return (a, b, 0)
                for c in range(1, B + 1):
                    C2 = c * c
                    if not is_square(A2 + C2):
                        continue
                    if tests == 2:
                        return (a, b, c)
                    if not is_square(B2 + C2):
                        continue
                    if tests == 3:
                        return (a, b, c)
                    if is_square(A2 + B2 + C2):
                        return (a, b, c)
    return None


if __name__ == "__main__":
    b_max = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    ok = all(is_square(v) == (math.isqrt(v) ** 2 == v) for v in range(0, 20000))
    print("odd-number square test agrees with isqrt on 0..19999:", ok)
    print("tests = 1 (a²+b² square):        ", search(b_max, 1), " expected (3, 4, 0)")
    print("tests = 2 (+ a²+c² square):      ", search(b_max, 2), " expected (3, 4, 4)")
    print("tests = 3 (Euler brick, b ≤ 30): ", search(b_max, 3), " expected None (smallest is 44, 117, 240)")
    print(f"tests = 4 (perfect cuboid, b ≤ {b_max}):", search(b_max, 4), " expected None")
