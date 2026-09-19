"""Reference algorithm for Lemoine's (Levy's) conjecture: every odd n > 5 is p + 2q with p and q prime.

The machine's order: for odd n = 7, 9, … it tries q = 2, 3, … with p = n − 2q, testing p first and then q, and stops at the first success; a counterexample is an odd n whose every q up to (n − 1)/2 fails, i.e. p = 1 fails. q = 1 is never prime, so starting at q = 2 loses nothing (the blank-tape boot enters n = 7 at q = 2 as well). Primality by trial division as the gadget does it (1 is composite).

    python reference.py [n_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")


def divides(d: int, p: int) -> bool:
    r = p
    while r >= d:
        r -= d
    return r == 0


def is_prime(p: int) -> bool:
    return p >= 2 and not any(divides(d, p) for d in range(2, p))


def tests(n: int, q: int = 2):
    """The blocks the machine tests for n from q on, in order: p, then q if p is prime, ending with the success or with p = 1."""
    while True:
        p = n - 2 * q
        yield p
        if is_prime(p):
            yield q
            if is_prime(q):
                return True
        if p == 1:
            return False
        q += 1


def representation(n: int):
    """(p, q) found in the machine's order, or None."""
    for q in range(2, (n - 1) // 2 + 1):
        p = n - 2 * q
        if is_prime(p) and is_prime(q):
            return p, q
    return None


def direct(n: int) -> bool:
    """The statement as written."""
    return any(is_prime(p) and is_prime(q) for p in range(2, n) for q in range(2, n) if p + 2 * q == n)


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 201
    for n in range(7, n_max + 1, 2):
        r = representation(n)
        assert (r is not None) == direct(n), n
        assert r is None or (r[0] + 2 * r[1] == n and is_prime(r[0]) and is_prime(r[1]))
    print("representations for n = 7..31:", [representation(n) for n in range(7, 32, 2)])
    print("odd n ≤", n_max, "without a representation:", [n for n in range(7, n_max + 1, 2) if representation(n) is None])
    print("odd n < 7 (excluded) with none:", [n for n in range(1, 7, 2) if not direct(n)])
    print("blocks tested for n = 31:", list(tests(31)))
