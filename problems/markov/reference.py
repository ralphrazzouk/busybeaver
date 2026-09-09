"""Reference algorithm for the Markov uniqueness search.

This is exactly the loop that ``markov.nql`` implements, written plainly so the two can be compared. The conjecture (Frobenius 1913) says every Markov number is the largest element of exactly one Markov triple x <= y <= z. The search halts on the first z with two or more such pairs (x, y).

Known Markov numbers: 1, 2, 5, 13, 29, 34, 89, 169, 194, 233, 433, 610, 985, ...
"""

from __future__ import annotations

from typing import Iterator


def pairs_with_max(z: int) -> list[tuple[int, int]]:
    """All (x, y) with 1 <= x <= y <= z and x^2 + y^2 + z^2 = 3xyz."""
    out = []
    for x in range(1, z + 1):
        for y in range(x, z + 1):
            if x * x + y * y + z * z == 3 * x * y * z:
                out.append((x, y))
    return out


def search(z_max: int) -> Iterator[tuple[int, list[tuple[int, int]]]]:
    """Yield (z, pairs) for every z <= z_max that is a Markov number."""
    for z in range(1, z_max + 1):
        p = pairs_with_max(z)
        if p:
            yield z, p


def first_counterexample(z_max: int) -> int | None:
    for z, p in search(z_max):
        if len(p) >= 2:
            return z
    return None


def markov_tree(limit: int) -> set[int]:
    """Markov numbers up to ``limit`` via Vieta jumping from (1, 1, 1).

    Independent of the brute-force search; used to cross-check it.
    """
    seen = set()
    todo = [(1, 1, 1)]
    while todo:
        x, y, z = sorted(todo.pop())
        if z > limit:
            continue
        seen.update((x, y, z))
        for a, b, c in ((y, z, 3 * y * z - x), (x, z, 3 * x * z - y), (x, y, 3 * x * y - z)):
            if c > z and c <= limit:
                todo.append((a, b, c))
    return {m for m in seen if m <= limit}


if __name__ == "__main__":
    import sys

    sys.stdout.reconfigure(encoding="utf-8")
    z_max = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    for z, p in search(z_max):
        flag = "  <-- COUNTEREXAMPLE" if len(p) >= 2 else ""
        print(f"z={z:>6}  pairs={p}{flag}")
    brute = {z for z, _ in search(z_max)}
    tree = markov_tree(z_max)
    print("brute-force == tree:", brute == tree, f"({len(brute)} Markov numbers <= {z_max})")
