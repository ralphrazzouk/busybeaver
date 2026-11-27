"""Reference algorithm for "no quasiperfect number" (sigma(n) = 2n + 1).

Every quasiperfect number is odd (indeed an odd square; Cattaneo 1951), so the search visits odd n >= 3 and sums the proper divisors by trial division, halting iff the sum is n + 1. The machine does exactly this with a unary budget of capacity n + 2 and saturating subtraction, halting iff one cell is left. Self-checks compare against a direct divisor sum, confirm by brute force that no even n has sigma(n) = 2n + 1 below the bound, and run the offset rigs the machine is tested with.

    python reference.py [n_max]
"""
from __future__ import annotations

import sys


def proper_divisor_sum(n: int) -> int:
    return sum(d for d in range(1, n) if n % d == 0)


def machine_halts_at(n: int, offset: int = 1) -> bool:
    """The machine's test for odd n with capacity n + 1 + offset: saturating subtraction leaves exactly one cell."""
    return max(0, n + 1 + offset - proper_divisor_sum(n)) == 1


def search(n_max: int, offset: int = 1):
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
        assert machine_halts_at(n) == (sigma[n] == 2 * n + 1)
    assert not [n for n in range(1, n_max + 1) if sigma[n] == 2 * n + 1]
    assert [n for n in range(2, 50) if sigma[n] == 2 * n] == [6, 28]
    rigs = {c: next(search(200, c), None) for c in (-4, -2, 0, 1)}
    assert rigs == {-4: 5, -2: 3, 0: None, 1: None}, rigs
    print(f"no n <= {n_max} has sigma(n) = 2n + 1 (even or odd); offset rigs halt at {rigs}")
