"""Candidate algorithm for a smaller hand-built Lehmer machine, checked against reference.py before any table is designed.

A counterexample n is composite with phi(n) | n - 1. Then n is odd (for even n > 2, phi(n) is even and n - 1 is odd) and squarefree (p^2 | n gives p | phi(n) and p | n, so p does not divide n - 1). For squarefree n, phi(n) = prod (p - 1), and prod (p - 1) | N exactly when the successive divisions N / (p_1 - 1) / (p_2 - 1) / ... are all exact. Hence the search needs no totient and no primality test:

    for odd n = 3, 5, 7, ...:
        m := n, X := n - 1, d := 3, found := 0
        while m > 1:
            if d | m:                       # d is the smallest factor of m, hence prime
                m := m / d
                if d | m: reject n          # not squarefree
                if (d - 1) does not divide X: reject n
                X := X / (d - 1); found += 1
            d += 2                          # m is odd, so only odd d
        halt iff found >= 2                 # composite (squarefree with at least two prime factors)

On tape this is trial division with quotients (the Giuga division routine), a ring that grows by two, and one bit for "found >= 2". Run as a script to compare with reference.py.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reference import totient  # noqa: E402


def lehmer_counterexample(n):
    return n > 1 and any(n % d == 0 for d in range(2, n)) and (n - 1) % totient(n) == 0


def factor_search(n):
    if n % 2 == 0:
        return False
    m, x, d, found = n, n - 1, 3, 0
    while m > 1:
        if m % d == 0:
            m //= d
            if m % d == 0 or x % (d - 1):
                return False
            x //= d - 1
            found += 1
        d += 2
    return found >= 2


def weak(n):
    """The same search with the (d - 1) | X test removed: halts on squarefree odd composites, so the test is exercised."""
    if n % 2 == 0:
        return False
    m, d, found = n, 3, 0
    while m > 1:
        if m % d == 0:
            m //= d
            if m % d == 0:
                return False
            found += 1
        d += 2
    return found >= 2


def totient_sieve(limit):
    """phi(n) for 0 <= n < limit by the product formula over a prime sieve; independent of reference.totient and of factor_search."""
    phi = list(range(limit))
    for p in range(2, limit):
        if phi[p] == p:  # untouched, so p is prime
            for k in range(p, limit, p):
                phi[k] -= phi[k] // p
    return phi


if __name__ == "__main__":
    for n in range(2, 300):
        assert factor_search(n) == lehmer_counterexample(n), n
    N = 200000
    phi = totient_sieve(N)
    for n in range(2, N):
        composite = phi[n] != n - 1
        assert factor_search(n) == (composite and (n - 1) % phi[n] == 0), n
    first_weak = next(n for n in range(3, N) if weak(n))
    print(f"factor search agrees with reference.py for n < 300 and with a totient sieve for n < {N} (no counterexamples); without the (d-1) | X test it halts at n = {first_weak}")
