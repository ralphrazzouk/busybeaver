"""Reference algorithm for "no odd perfect number".

For odd n, sum the proper divisors by trial division: d | n iff repeatedly subtracting d from n leaves exactly 0. The machines run this loop with d from 1 to n − 1 and halt iff the sum equals n.

    python reference.py [n_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def divides(d: int, n: int) -> bool:
    r = n
    while r >= d:
        r -= d
    return r == 0


def proper_divisor_sum(n: int) -> int:
    return sum(d for d in range(1, n) if divides(d, n))


def search(n_max: int, start: int = 3):
    for n in range(start, n_max + 1, 2):
        if proper_divisor_sum(n) == n:
            yield n


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 2001
    even_perfect = [n for n in range(2, 500, 2) if proper_divisor_sum(n) == n]
    print("even perfect numbers below 500 (sanity):", even_perfect, " expected [6, 28, 496]")
    print(f"odd n <= {n_max} with divisor sum 4 (rig check):", [n for n in range(3, 50, 2) if proper_divisor_sum(n) == 4])
    print(f"odd perfect numbers <= {n_max}:", list(search(n_max)))
