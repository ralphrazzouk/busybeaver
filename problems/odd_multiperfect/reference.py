"""Reference algorithm for "no odd multiperfect number": no odd n > 1 divides sigma(n).

For odd n the machine subtracts every odd proper divisor from a budget of capacity n with wrap-around and halts iff the budget ends empty, i.e. n | s(n) for the proper-divisor sum s(n) >= 1, equivalently n | sigma(n). Self-checks: the wrap-around budget agrees with modular arithmetic for every capacity, the even multiperfect numbers below the bound are found when evens are admitted (6, 28, 120, 496, 672, 8128, ...), and no odd n in range divides sigma(n).

    python reference.py [n_max]
"""
from __future__ import annotations

import sys


def wsub(cap: int, budget: int, units: int) -> int:
    for _ in range(units):
        budget = cap - 1 if budget == 0 else budget - 1
    return budget


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 200001
    sigma = [0] * (n_max + 1)
    for d in range(1, n_max + 1):
        for k in range(d, n_max + 1, d):
            sigma[k] += d
    for cap in range(1, 30):
        for units in range(1, 80):
            assert wsub(cap, cap, units) == (-units) % cap
    for n in range(3, 2001, 2):
        assert (wsub(n, n, sigma[n] - n) == 0) == (sigma[n] % n == 0)
    even = [n for n in range(2, 10000) if sigma[n] % n == 0]
    assert even[:6] == [6, 28, 120, 496, 672, 8128], even
    odd = [n for n in range(3, n_max + 1, 2) if sigma[n] % n == 0]
    assert odd == [], odd
    print(f"no odd 1 < n <= {n_max} divides sigma(n); multiperfect numbers below 10^4: {even}")
