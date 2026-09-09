"""Register-level algorithm for the hand-built Markov machine.

The naive search compares two growing quantities L = x²+y²+z² and R = 3xyz for equality at every (x, y). Equality of two unary blocks is expensive on a 2-symbol tape (marking needs a third symbol or restore sweeps). This module validates a reformulation that needs only *zero tests* and *monotone decrements*, which are cheap.

Fix z ≥ 2 and x. Put f(y) = 3xz·y − (x² + y² + z²) = R − L. Then

    f(y+1) − f(y) = 3xz − (2y + 1) ≥ 3z − (2z + 1) = z − 1 > 0   for y ≤ z,

so f is strictly increasing on 1..z and has at most one zero there. Write A = x² + z² + 1 (= L at y = 1) and B = 3xz (= R at y = 1). Then f(1) = B − A, and f(y) = 0 for some y ≤ z iff, starting from G = A − B ≥ 0, the successive subtractions G −= B − 3, G −= B − 5, G −= B − 7, ... hit exactly 0 before going negative or running past y = z. If B > A there is no solution for this x.

A and B are maintained across x by additions only:
    A(x+1) = A(x) + 2x + 1,     B(x+1) = B(x) + 3z,
and across z (at x = 1) by
    A(1, z+1) = A(1, z) + 2z + 1,   B(1, z+1) = B(1, z) + 3.

So the whole search uses: increment, add-one-block-to-another, decrement with zero test. No multiplication, no equality test between two blocks.

The pairs are ORDERED (x, y ∈ 1..z). For z ≥ 3 no Markov triple has x = y, so the ordered count is twice the unordered count and the conjecture fails at z iff the ordered count reaches 3. For z = 1, 2 the ordered count is 1.
z = 1 is the one case where the step B − (2y+1) is 0 (x = y = 1, B = 3); the hit at y = 1 is found before any step is taken, so no special case is needed.
"""

from __future__ import annotations

import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reference import pairs_with_max  # noqa: E402


def ordered_hits(z: int) -> list[tuple[int, int]]:
    """All ordered (x, y) in 1..z with x²+y²+z² = 3xyz, found with the G-algorithm."""
    out = []
    A = z * z + 2          # x = 1: x² + z² + 1
    B = 3 * z              # x = 1: 3xz
    for x in range(1, z + 1):
        if A >= B:
            G = A - B
            dy = 3          # 2y + 1 at y = 1
            for y in range(1, z + 1):
                if G == 0:
                    out.append((x, y))
                    break   # f strictly increasing: at most one root ≤ z
                step = B - dy
                if G < step:
                    break
                G -= step
                dy += 2
        A += 2 * x + 1
        B += 3 * z
    return out


def first_counterexample(z_max: int) -> int | None:
    for z in range(1, z_max + 1):
        if len(ordered_hits(z)) >= 3:
            return z
    return None


def main() -> int:
    z_max = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    ok = True
    for z in range(1, z_max + 1):
        brute = pairs_with_max(z)                       # unordered x ≤ y
        expected = set(brute) | {(y, x) for x, y in brute}
        got = set(ordered_hits(z))
        if got != expected:
            ok = False
            print(f"MISMATCH z={z}: G-algorithm {sorted(got)} vs brute {sorted(expected)}")
        if z >= 3 and any(x == y for x, y in brute):
            ok = False
            print(f"x == y solution at z={z}: {brute}")
        if z >= 3 and len(got) % 2:
            ok = False
            print(f"odd ordered count at z={z}")
    markov = [z for z in range(1, z_max + 1) if ordered_hits(z)]
    print(f"Markov numbers <= {z_max}: {markov}")
    print(f"first counterexample <= {z_max}: {first_counterexample(z_max)}")
    print("ALL OK" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
