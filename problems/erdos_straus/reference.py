"""Reference algorithm for the Erdős–Straus conjecture: 4/n = 1/x + 1/y + 1/z for all n ≥ 2.

Multiplication-free search (what the machines run). For n ≥ 2 and x ≥ 1 put D = 4x − n. A solution with this x needs D > 0, and then z = nxy / (4xy − n(x+y)) must be a positive integer. With A(y) = 4xy − n(x+y) = yD − nx and N(y) = nxy = y·nx everything is linear in y:

    A(y+1) = A(y) + D,      N(y+1) = N(y) + nx,

and y is bounded by A ≤ nx (equivalent to y ≤ 2nx/D, i.e. y ≤ z with y the middle term). Since any solution can be ordered x ≤ y ≤ z, restricting to x ≤ 3n/4 (4x ≤ 3n) loses nothing, and A > 0 needs y > nx/D. So for each n:

    for x with n/4 < x ≤ 3n/4:  (D = 4x − n ≥ 1, NX = nx)
        y := 1, A := D − NX (as the pair (Aneg, A) with Aneg = NX − yD while positive), N := NX
        advance y while A ≤ 0
        while A ≤ NX:  if A | N: found;  y += 1, A += D, N += NX
    if nothing found: halt

    python reference.py [n_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def has_solution(n: int) -> bool:
    for x in range(1, n + 1):
        D = 4 * x - n
        if D <= 0:
            continue
        if 4 * x > 3 * n:
            break
        NX = n * x
        # A(y) = y*D - NX, N(y) = y*NX; start at y = 1
        y, A, N = 1, D - NX, NX
        while A <= 0:                       # y ≤ NX / D: no positive denominator yet
            y, A, N = y + 1, A + D, N + NX
        while A <= NX:                      # y ≤ 2nx/D
            if N % A == 0:
                return True
            y, A, N = y + 1, A + D, N + NX
    return False


def brute(n: int, limit: int = 400) -> bool:
    for x in range(1, limit):
        for y in range(x, limit):
            for z in range(y, 4 * limit):
                if 4 * x * y * z == n * (x * y + y * z + z * x):
                    return True
    return False


if __name__ == "__main__":
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    print("agrees with brute force for n = 2..60:", all(has_solution(n) == brute(n) for n in range(2, 61)))
    print(f"n in 2..{n_max} without a solution (search):", [n for n in range(2, n_max + 1) if not has_solution(n)])
