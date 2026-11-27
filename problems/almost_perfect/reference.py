"""Reference algorithm for "no odd almost-perfect number other than 1" (sigma(n) = 2n - 1).

Almost-perfect numbers satisfy sigma(n) = 2n - 1; every power of 2 is one, 1 included, and no other is known. Whether an odd one other than 1 exists is open. The search visits odd n >= 3 and halts iff the proper divisors sum to n - 1. The machine does this with a unary budget of capacity n and saturating subtraction, halting iff one cell is left. Self-checks compare against a direct divisor sum, confirm the powers of 2 are the only almost-perfect numbers below the bound, and run the offset rigs.

    python reference.py [n_max]
"""
from __future__ import annotations

import sys


def proper_divisor_sum(n: int) -> int:
    return sum(d for d in range(1, n) if n % d == 0)


def machine_halts_at(n: int, offset: int = -1) -> bool:
    """The machine's test for odd n with capacity n + 1 + offset: saturating subtraction leaves exactly one cell."""
    return max(0, n + 1 + offset - proper_divisor_sum(n)) == 1


def search(n_max: int, offset: int = -1):
    for n in range(3, n_max + 1, 2):
        if machine_halts_at(n, offset):
            yield n


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 20001
    sigma = [0] * (n_max + 1)
    for d in range(1, n_max + 1):
        for k in range(d, n_max + 1, d):
            sigma[k] += d
    for n in range(3, min(n_max, 3001), 2):
        assert machine_halts_at(n) == (sigma[n] == 2 * n - 1)
    almost = [n for n in range(1, n_max + 1) if sigma[n] == 2 * n - 1]
    assert almost == [2 ** k for k in range(n_max.bit_length()) if 2 ** k <= n_max], almost
    rigs = {c: next(search(200, c), None) for c in (-4, -2, -1, 0)}
    assert rigs == {-4: 5, -2: 3, -1: None, 0: None}, rigs
    print(f"almost-perfect numbers <= {n_max} are exactly the powers of 2; offset rigs halt at {rigs}")
