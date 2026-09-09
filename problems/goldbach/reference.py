"""Reference algorithm for Goldbach's conjecture: every even number ≥ 4 is a sum of two primes.

For each E the machine tries p = 2, 3, …, E−2 and asks whether p and E − p are both prime, by trial division. It halts iff some E has no such pair.

The `step` parameter is what the rigs use: with step 1 the same search runs over *every* integer from 4, and 11 is the first that is not a sum of two primes, so the machine must halt there, which exercises the whole program including the halt path.

    python reference.py [e_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def divides(d: int, v: int) -> bool:
    r = v
    while r >= d:
        r -= d
    return r == 0


def is_prime(v: int) -> bool:
    """v ≥ 2 with no divisor in 2..v−1, the machine's test, which needs v ≥ 2."""
    return v >= 2 and not any(divides(d, v) for d in range(2, v))


def search(e_max: int, step: int = 2):
    """The first E ≥ 4 (stepping by `step`) that is not a sum of two primes, or None."""
    for E in range(4, e_max + 1, step):
        if not any(is_prime(p) and is_prime(E - p) for p in range(2, E - 1)):
            return E
    return None


if __name__ == "__main__":
    e_max = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    print("primes below 40:", [v for v in range(40) if is_prime(v)])
    print("step 1 (every integer from 4):", search(e_max, 1), " expected 11")
    print(f"step 2 (Goldbach, E ≤ {e_max}):  ", search(e_max, 2), " expected None")
    pairs = {E: next((p, E - p) for p in range(2, E - 1) if is_prime(p) and is_prime(E - p))
             for E in range(4, 21, 2)}
    print("witnesses:", pairs)
