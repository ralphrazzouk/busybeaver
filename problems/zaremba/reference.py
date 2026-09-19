"""Finite reference for Zaremba's conjecture, allowing either finite CF expansion.

For 0 < b < d, the canonical expansion [0; ..., q] also has the expansion [0; ..., q - 1, 1]. Thus all nonfinal Euclid quotients must be at most the bound, but the final one may be bound + 1. Coprimality is a separate requirement.

    python problems/zaremba/reference.py [d_max] [bound]
"""

from __future__ import annotations

from math import gcd
import sys


def _positive(value: int, name: str, minimum: int = 1) -> None:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer")
    if value < minimum:
        raise ValueError(f"{name} must be >= {minimum}")


def _pair(d: int, b: int) -> None:
    _positive(d, "d", 2)
    _positive(b, "b")
    if b >= d:
        raise ValueError("b must be less than d")


def euclid_ok(d: int, b: int, bound: int = 5) -> bool:
    """Accept coprime pairs with a bounded expansion, including trailing 1."""
    _pair(d, b)
    _positive(bound, "bound")
    x, y = d, b
    while y:
        q, r = divmod(x, y)
        if not r:
            return y == 1 and q <= bound + 1
        if q > bound:
            return False
        x, y = y, r
    raise AssertionError("positive input must reach a final quotient")


def cf_quotients(b: int, d: int) -> list[int]:
    """Canonical partial quotients of b/d after the leading 0."""
    _pair(d, b)
    out = []
    x, y = d, b
    while y:
        q, r = divmod(x, y)
        out.append(q)
        x, y = y, r
    return out


def cf_expansions(b: int, d: int) -> tuple[list[int], list[int]]:
    """Both positive finite expansions, without their leading zero."""
    canonical = cf_quotients(b, d)
    return canonical, canonical[:-1] + [canonical[-1] - 1, 1]


def cf_ok(d: int, b: int, bound: int = 5) -> bool:
    """Independent formulation: explicitly construct and test both expansions."""
    _pair(d, b)
    _positive(bound, "bound")
    return gcd(b, d) == 1 and any(all(q <= bound for q in qs) for qs in cf_expansions(b, d))


def witness(d: int, bound: int = 5) -> int | None:
    _positive(d, "d", 2)
    _positive(bound, "bound")
    return next((b for b in range(1, d) if euclid_ok(d, b, bound)), None)


def first_failure(bound: int, d_max: int) -> int | None:
    _positive(bound, "bound")
    _positive(d_max, "d_max", 2)
    return next((d for d in range(2, d_max + 1) if witness(d, bound) is None), None)


if __name__ == "__main__":
    d_max = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    bound = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    _positive(d_max, "d_max", 2)
    _positive(bound, "bound")
    for d in range(2, d_max + 1):
        for b in range(1, d):
            assert euclid_ok(d, b, bound) == cf_ok(d, b, bound), (d, b, bound)
    print(f"Euclid agrees with both CF expansions for d <= {d_max}, bound {bound}")
    print("witnesses b for d = 2..20:", [witness(d, bound) for d in range(2, 21)])
    print(f"d <= {d_max} without a witness at bound {bound}:", [d for d in range(2, d_max + 1) if witness(d, bound) is None])
    for cap in (1, 2, 3, 4):
        print(f"bound {cap}: first failing d =", first_failure(cap, d_max))
