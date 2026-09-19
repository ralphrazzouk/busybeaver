"""Reference algorithm for Giuga's conjecture (Agoh–Giuga).

The conjecture says that n ≥ 2 is prime iff 1 + 2^(n−1) + … + (n−1)^(n−1) ≡ −1 (mod n). Primes satisfy the congruence by Fermat's little theorem; the conjecture is that no composite does. The preserved compiled machine computes the power sum; the independent hand machine uses the equivalent squarefree Giuga-plus-Korselt divisor criterion, not the ordinary Giuga-number condition alone.

    python reference.py [n_max]
"""

from __future__ import annotations

import sys


def power_sum_mod(n: int) -> int:
    """Σ_{i=1}^{n−1} i^(n−1) mod n, as the machine does it: a := a·i mod n, (n−1) times, then sum := (sum + a) mod n."""
    total = 0
    for i in range(1, n):
        a = 1
        for _ in range(n - 1):
            a = (a * i) % n
        total = (total + a) % n
    return total


def is_composite(n: int) -> bool:
    return any(n % d == 0 for d in range(2, n))


def prime_divisors(n: int) -> list[int]:
    """Distinct prime factors, independently obtained by stripping repeated factors."""
    if n < 2:
        raise ValueError("requires n >= 2")
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def divisor_criterion(n: int) -> bool:
    """Equivalent to the power-sum congruence, INCLUDING primes; not itself a counterexample predicate."""
    factors = prime_divisors(n)
    return all(n % (p * p) != 0 and (n // p - 1) % p == 0 and (n - 1) % (p - 1) == 0 for p in factors)


def ordinary_giuga(n: int) -> bool:
    """The weaker Giuga-number condition. In particular 30 passes this but fails divisor_criterion."""
    factors = prime_divisors(n)
    return len(factors) > 1 and all(n % (p * p) != 0 and (n // p - 1) % p == 0 for p in factors)


def first_composite_with_residue(t_of_n, n_max: int):
    """First composite n ≤ n_max with power_sum_mod(n) == t_of_n(n), or None."""
    return next((n for n in range(3, n_max + 1) if is_composite(n) and power_sum_mod(n) == t_of_n(n)), None)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    for n in range(2, n_max + 1):
        assert power_sum_mod(n) == sum(pow(i, n - 1, n) for i in range(1, n)) % n
        if not is_composite(n):
            assert power_sum_mod(n) == n - 1, n
    print("residues for n = 3..20:", [power_sum_mod(n) for n in range(3, 21)])
    print("composite n ≤", n_max, "with residue n − 1 (Giuga counterexamples):", [n for n in range(3, n_max + 1) if is_composite(n) and power_sum_mod(n) == n - 1])
    print("rig targets: first composite with residue 0:", first_composite_with_residue(lambda n: 0, n_max),
          " residue n − 2:", first_composite_with_residue(lambda n: n - 2, n_max),
          " residue 1:", first_composite_with_residue(lambda n: 1, n_max))
