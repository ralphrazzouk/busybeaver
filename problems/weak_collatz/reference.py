"""Reference algorithm for the weak Collatz conjecture: the only cycle of the 3x+1 map on the positive integers is 1 → 4 → 2 → 1.

A cycle other than {1, 2, 4} must contain an element ≥ 5, because 3 leaves {1,2,3,4} at once (3 → 10) and {1, 2, 4} is closed. So the search starts each orbit at n ≥ 5 and asks whether it comes back to n within k steps; every (n, k) is eventually tried.

The machine iterates the orbit rather than recomputing it: v := n, then one map step per k, comparing with n each time. Halving and the parity test are one loop (subtract 2 until 0 or 1 is left), and 3v+1 is read off the same half: if v = 2h+1 then 3v+1 = 6h+4.

    python reference.py [b_max]
"""

from __future__ import annotations

import sys

sys.stdout.reconfigure(encoding="utf-8")   # the notes below use φ, ², ≤ …


def step(v: int) -> int:
    """The 3x+1 map, in the machine's form: h = v // 2 with the parity as a by-product."""
    h, rest = divmod(v, 2)
    return h if rest == 0 else 6 * h + 4          # 6h + 4 = 3(2h+1) + 1


def search(b_max: int, start: int = 5):
    """First (n, k) with the orbit of n returning to n in k steps, in the machine's order."""
    for B in range(1, b_max + 1):
        for n in range(start, start + B):
            v = n
            for k in range(1, B + 1):
                v = step(v)
                if v == n:
                    return (n, k)
    return None


if __name__ == "__main__":
    b_max = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    assert all(step(v) == (v // 2 if v % 2 == 0 else 3 * v + 1) for v in range(1, 5000))
    print("map agrees with 3x+1 on 1..4999: True")
    print("from n = 1 (the known cycle):", search(b_max, 1), " expected (1, 3)")
    print("from n = 4 (the known cycle):", search(b_max, 4), " expected (4, 3)")
    print("from n = 2 (the known cycle):", search(b_max, 2), " expected (2, 3)")
    print(f"from n = 5, B ≤ {b_max}:", search(b_max, 5), " expected None")
    print("orbit of 27 climbs to:", max((lambda v: [v := step(v) for _ in range(112)])(27)))
