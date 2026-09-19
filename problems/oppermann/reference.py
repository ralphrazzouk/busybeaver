"""Reference algorithm for Oppermann's conjecture: for every n ≥ 2 a prime strictly between n² − n and n², and one strictly between n² and n² + n.

The two half-intervals of every n are the open intervals between consecutive quarter-squares ⌊k²/4⌋ = 1, 2, 4, 6, 9, 12, 16, … (k ≥ 3): squares and pronic numbers alternate. Interval k, from ⌊k²/4⌋ to ⌊(k+1)²/4⌋, has ⌊(k−1)/2⌋ candidates, and a single running counter visits every interval with no squaring. Primality by trial division: p is prime iff no d in 2..p−1 divides it.

    python reference.py [k_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use ², ⌊ …


def divides(d: int, p: int) -> bool:
    r = p
    while r >= d:
        r -= d
    return r == 0


def is_prime(p: int) -> bool:
    return p >= 2 and not any(divides(d, p) for d in range(2, p))


def quarter_square(k: int) -> int:
    return k * k // 4


def search(k_max: int):
    """Yield (k, number of primes in (⌊k²/4⌋, ⌊(k+1)²/4⌋)) for k = 3..k_max, walking p continuously."""
    p = quarter_square(3)
    for k in range(3, k_max + 1):
        found = 0
        for _ in range((k - 1) // 2):
            p += 1
            if is_prime(p):
                found += 1
        yield k, found
        p += 1                      # skip the right end, a square or a pronic number
        assert p == quarter_square(k + 1)


def half_intervals(n_max: int):
    """Oppermann's statement as written: both half-intervals of n = 2..n_max, with their prime counts."""
    for n in range(2, n_max + 1):
        lo = sum(1 for p in range(n * n - n + 1, n * n) if is_prime(p))
        hi = sum(1 for p in range(n * n + 1, n * n + n) if is_prime(p))
        yield n, lo, hi


if __name__ == "__main__":
    k_max = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rows = list(search(k_max))
    print("primes per quarter-square interval for k = 3..14:", [f for _, f in rows[:12]])
    print("intervals with no prime up to k =", k_max, ":", [k for k, f in rows if f == 0])
    # the quarter-square walk is the statement: interval 2n − 1 is (n² − n, n²), interval 2n is (n², n² + n)
    by_k = dict(rows)
    for n, lo, hi in half_intervals(k_max // 2):
        assert (lo, hi) == (by_k[2 * n - 1], by_k[2 * n]), n
    print("half-intervals of n = 2..", k_max // 2, "agree with the quarter-square walk")
    print("sanity: primes below 40:", [p for p in range(40) if is_prime(p)])
