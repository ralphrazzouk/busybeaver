"""Reference algorithm for Lehmer's totient problem: does φ(n) | n − 1 imply n prime?

Open since Lehmer 1932. A counterexample is a *composite* n with φ(n) dividing n − 1; any such n is known to be odd, squarefree, with at least 15 prime factors and greater than 10³⁰, so the machine will not halt in practice.

Two things make this cheap for a register machine with no multiplication and no gcd:

* **φ is counted, not factored.** φ(n) = #{k ≤ n : gcd(k, n) = 1}, and gcd(k, n) = 1 is tested by trial division: some d in 2..k divides both k and n. Divisibility is repeated subtraction, which is the same primitive the odd-perfect and Legendre machines use.
* **Primality comes free.** For n ≥ 2, φ(n) = n − 1 exactly when n is prime, so the composite test is a subtraction of the number already computed, no second search.

    python reference.py [n_max]
"""

from __future__ import annotations

import math
import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def divides(d: int, v: int) -> bool:
    """d | v, by repeated subtraction, what the machine does."""
    r = v
    while r >= d:
        r -= d
    return r == 0


def coprime(k: int, n: int) -> bool:
    """gcd(k, n) == 1, by trying every common divisor d in 2..k."""
    for d in range(2, k + 1):
        if divides(d, k) and divides(d, n):
            return False
    return True


def totient(n: int) -> int:
    """φ(n), by counting the k in 1..n coprime to n."""
    return sum(1 for k in range(1, n + 1) if coprime(k, n))


def search(n_max: int, shift: int = -1, require_composite: bool = True):
    """Yield n in 2..n_max with φ(n) | n + shift, composite unless told otherwise.

    shift = -1 is Lehmer's problem. shift = +1 is a rig: it has the known solution n = 15.
    """
    for n in range(2, n_max + 1):
        phi = totient(n)
        if not divides(phi, n + shift):
            continue
        if require_composite and phi == n - 1:      # φ(n) = n − 1  ⇔  n is prime
            continue
        yield n


def first(n_max: int, **kw):
    return next(iter(search(n_max, **kw)), None)


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 40

    div_ok = all(divides(d, v) == (v % d == 0) for v in range(0, 400) for d in range(1, 40))
    print("subtractive divisibility agrees with % on v < 400, d < 40:", div_ok)

    phi_ok = all(totient(n) == sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)
                 for n in range(1, 120))
    print("counted totient agrees with gcd-counted totient for n < 120:", phi_ok)

    small = [totient(n) for n in range(1, 16)]
    print("phi(1..15):", small, " expected [1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8]")

    prime_ok = all((totient(n) == n - 1) == (n > 1 and all(n % d for d in range(2, n)))
                   for n in range(2, 200))
    print("phi(n) = n - 1 iff n is prime, for 2 <= n < 200:", prime_ok)

    # the rigs
    print("first n with phi(n) = 8: ", next(n for n in range(2, 100) if totient(n) == 8), " expected 15")
    print("n <= 200 with phi(n) = 3:", [n for n in range(2, 200) if totient(n) == 3], " expected []")
    print("first composite n with phi(n) | n+1:", first(60, shift=1), " expected 15")
    print("first n with phi(n) | n-1, primes allowed:", first(60, require_composite=False), " expected 2")

    # the conjecture
    hits = list(search(n_max))
    print(f"composite n <= {n_max} with phi(n) | n-1:", hits, " expected []")
