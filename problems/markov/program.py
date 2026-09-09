"""The register-level program the hand-built machine implements, exactly.

Refinement of g_algorithm.py:
  * no explicit y ≤ z bound: G = -f(y) ≥ 0 iff y ≤ y1 < z, so the y-loop ends by G going negative (or by a hit) on its own;
  * no x register: V = 2x+1 is kept instead, W = 2y+1 instead of y;
  * the x-loop ends when D = A − B would go negative (x beyond ~0.382 z). For z ≥ 2 this happens before x exceeds z; for z = 1 it never does (D(x) = x² − 3x + 2 ≥ 0 for all x), so the machine starts at z = 2. The conjecture at z = 1 is trivial ((1,1,1) is the only triple).
  * D0 = D at x = 1 is carried across z by D0 += 2z − 4 (D0(z) = (z−1)(z−2)).

Registers: z, D0, D, B, V, W, G, H. Operations: append k, copy P into Q (non-destructive read of P), subtract P from Q with failure on underflow, kill a register. Halt when H reaches 3 (third ordered hit at one z).
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reference import pairs_with_max  # noqa: E402


def run(z_max: int, halt_threshold: int = 3):
    """Yield ('hit', z, H) and ('round', z, D0) events; stop at z_max or halt."""
    z, D0 = 2, 0
    while z <= z_max:
        yield ("round", z, D0)
        B = 0
        D = D0
        V = 3
        H = 0
        while True:                      # x-loop
            B += 3 * z                   # B = 3xz; B was killed at round start
            G = D
            W = 3
            while True:                  # y-loop
                if G == 0:
                    H += 1
                    yield ("hit", z, H)
                    if H == halt_threshold:
                        yield ("halt", z, H)
                        return
                    break
                G += W
                if G < B:
                    break
                G -= B
                W += 2
            D += V
            if D < 3 * z:
                break
            D -= 3 * z
            V += 2
        z += 1
        D0 += 2 * z - 4


def main() -> int:
    z_max = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    hits: dict[int, int] = {}
    ok = True
    for ev, z, val in run(z_max):
        if ev == "hit":
            hits[z] = val
        elif ev == "round":
            if val != (z - 1) * (z - 2):
                ok = False
                print(f"D0 wrong at z={z}: {val}")
    for z in range(2, z_max + 1):
        unordered = len(pairs_with_max(z))
        expected = unordered if z <= 2 else 2 * unordered
        if hits.get(z, 0) != expected:
            ok = False
            print(f"z={z}: machine hits {hits.get(z, 0)}, expected {expected}")
    print("Markov numbers:", [z for z in sorted(hits)])
    for t in (1, 2, 3):
        halt = [e for e in run(z_max, t) if e[0] == "halt"]
        print(f"threshold {t}: {'halts at z=%d' % halt[0][1] if halt else 'no halt'}")
    print("ALL OK" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
