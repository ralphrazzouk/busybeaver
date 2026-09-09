"""Reference algorithm for Brocard's problem: n! + 1 = m² only for n = 4, 5, 7.

The search from n = 8: is f + 1 a perfect square, where f = n!? Squares are sums of consecutive odd numbers, so subtract 1, 3, 5, … from r = f + 1: r reaches exactly 0 iff f + 1 is a square; if r drops below the next odd number it is not. This is the loop the machines run.

    python reference.py [n_max]
"""

from __future__ import annotations

import math
import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def is_square_by_odds(v: int) -> bool:
    r, w = v, 1
    while True:
        if r == 0:
            return True
        if r < w:
            return False
        r -= w
        w += 2


def search(n_max: int, start: int = 8):
    """Yield n in [start, n_max] with n! + 1 a perfect square."""
    f = math.factorial(start - 1)
    for n in range(start, n_max + 1):
        f *= n
        if is_square_by_odds(f + 1):
            yield n


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    ok = all(is_square_by_odds(v) == (math.isqrt(v) ** 2 == v) for v in range(0, 5000))
    known = list(search(n_max, start=1))
    print("odd-number square test agrees with isqrt on 0..4999:", ok)
    print(f"n with n!+1 square, n <= {n_max} (from n = 1):", known, " expected [4, 5, 7]")
    print(f"counterexamples in 8..{n_max}:", list(search(n_max)))
