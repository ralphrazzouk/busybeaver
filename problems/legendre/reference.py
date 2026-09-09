"""Reference algorithm for Legendre's conjecture: a prime strictly between n² and (n+1)².

The candidates for n are n² + 1, …, n² + 2n (2n of them); the next value is (n+1)², which is skipped, and the counter runs on: no squaring is needed. Primality by trial division: p is prime iff no d in 2..p−1 divides it (d | p iff repeatedly subtracting d from p leaves exactly 0).

    python reference.py [n_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def divides(d: int, p: int) -> bool:
    r = p
    while r >= d:
        r -= d
    return r == 0


def is_prime(p: int) -> bool:
    return p >= 2 and not any(divides(d, p) for d in range(2, p))


def search(n_max: int):
    """Yield (n, number of primes in (n², (n+1)²)) for n = 1..n_max, walking p continuously."""
    p = 1
    for n in range(1, n_max + 1):
        found = 0
        for _ in range(2 * n):
            p += 1
            if is_prime(p):
                found += 1
        yield n, found
        p += 1                      # skip (n+1)² itself
        assert p == (n + 1) ** 2


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rows = list(search(n_max))
    print("primes per interval (n²,(n+1)²) for n = 1..12:", [f for _, f in rows[:12]])
    print("intervals with no prime up to n =", n_max, ":", [n for n, f in rows if f == 0])
    print("sanity: primes below 40:", [p for p in range(40) if is_prime(p)])
