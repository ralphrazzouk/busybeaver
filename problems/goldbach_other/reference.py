"""Reference algorithm for Goldbach's other conjecture, refined: 5777 and 5993 are the only odd numbers n >= 3 that are not p + 2a^2 with p prime and a >= 0.

With a >= 0 the primes are representable (a = 0), so the exceptions among odd n >= 3 are exactly Goldbach's odd composites with no representation. The search tests p = n - 2a^2 for a = 0, 1, ... while p >= 1 and counts the n with no prime; the machine halts at the third such n. Self-checks: the exceptions below the bound are exactly 5777 and 5993, the a-loop agrees with a direct search, and the rig that treats every prime as composite fails at 3, 5 and 7, so it halts at n = 7.

    python reference.py [n_max]
"""
from __future__ import annotations

import sys


def is_prime(x: int) -> bool:
    return x > 1 and all(x % d for d in range(2, int(x ** 0.5) + 1))


def representable(n: int, prime=is_prime) -> bool:
    """The machine's loop: p = n - 2a^2 for a = 0, 1, ... while p >= 1."""
    a = 0
    while n - 2 * a * a >= 1:
        if prime(n - 2 * a * a):
            return True
        a += 1
    return False


def halting_n(n_max: int, prime=is_prime, threshold: int = 3):
    failures = 0
    for n in range(3, n_max + 1, 2):
        if not representable(n, prime):
            failures += 1
            if failures == threshold:
                return n
    return None


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 100001
    sieve = bytearray([1]) * (n_max + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n_max ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    fast_prime = lambda x: x >= 0 and sieve[x] == 1
    exceptions = [n for n in range(3, n_max + 1, 2) if not representable(n, fast_prime)]
    assert exceptions == [5777, 5993][:len([e for e in (5777, 5993) if e <= n_max])], exceptions
    assert all(representable(n) == representable(n, fast_prime) for n in range(3, 2001, 2))
    assert all(any(is_prime(n - 2 * a * a) for a in range(0, n) if 2 * a * a < n) == representable(n) for n in range(3, 2001, 2))
    assert halting_n(100, prime=lambda x: False) == 7
    assert halting_n(n_max, fast_prime) is None
    print(f"exceptions among odd 3 <= n <= {n_max}: {exceptions}; no third exception; the all-composite rig halts at n = 7")
