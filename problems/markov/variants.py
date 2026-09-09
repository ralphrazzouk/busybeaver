"""Compile several NQL formulations of the Markov search and report state counts.

Every variant must be a correct reduction (halts iff the uniqueness conjecture is false). Variants that change the *counting* (ordered vs unordered pairs) rely on the lemma that for z >= 3 no Markov triple has x == y, so the ordered count is exactly twice the unordered count; see the docstring of `ORDERED`.

Usage: python variants.py            # compile all, print table
       python variants.py NAME       # also run check-style sanity on that one
"""

from __future__ import annotations

import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
SCRATCH = os.path.join(ROOT, "scratch")

from bb.nql import compile_text  # noqa: E402

BASELINE = open(os.path.join(HERE, "markov.nql"), encoding="utf-8").read()

# `found` flag instead of a counter; compare inline.
FLAG = """
global z; global x; global y; global found; global go;
proc main() {
    go = 1; z = 1;
    while (0 < go) {
        found = 0; x = 1;
        while (x <= z) {
            y = x;
            while (y <= z) {
                if (x * x + y * y + z * z == 3 * x * y * z) {
                    if (0 < found) { return; }
                    found = 1;
                }
                y = y + 1;
            }
            x = x + 1;
        }
        z = z + 1;
    }
}
"""

# Incremental arithmetic, unordered pairs x <= y <= z, no multiplication.
#   xx = x^2, zz = z^2, xz3 = 3xz, r0 = 3x^2 z (= rhs at y = x)
INCR_UNORDERED = """
global z; global x; global y; global zz; global xx; global xz3; global r0;
global lhs; global rhs; global found; global go;
proc main() {
    go = 1; z = 1; zz = 1;
    while (0 < go) {
        found = 0; x = 1; xx = 1;
        xz3 = z + z + z; r0 = xz3;
        while (x <= z) {
            y = x; lhs = xx + xx + zz; rhs = r0;
            while (y <= z) {
                if (lhs == rhs) { if (0 < found) { return; } found = 1; }
                lhs = lhs + y + y + 1;
                rhs = rhs + xz3;
                y = y + 1;
            }
            r0 = r0 + xz3 + xz3 + z + z + z;
            xz3 = xz3 + z + z + z;
            xx = xx + x + x + 1;
            x = x + 1;
        }
        zz = zz + z + z + 1;
        z = z + 1;
    }
}
"""

# Incremental arithmetic over ORDERED pairs 1 <= x, y <= z.
# Lemma: for z >= 3 every Markov triple has x != y (2x^2 + z^2 = 3x^2 z forces
# (x,z) in {(1,1),(1,2)}), so ordered count = 2 * unordered count, and the
# conjecture fails at z iff ordered count >= 3. For z = 1, 2 the ordered
# count is 1. Starting y at 1 removes the r0 register.
ORDERED = """
global z; global x; global y; global zz; global xx; global xz3;
global lhs; global rhs; global count; global go;
proc main() {
    go = 1; z = 1; zz = 1;
    while (0 < go) {
        count = 0; x = 1; xx = 1; xz3 = z + z + z;
        while (x <= z) {
            y = 1; lhs = xx + zz + 1; rhs = xz3;
            while (y <= z) {
                if (lhs == rhs) { count = count + 1; }
                lhs = lhs + y + y + 1;
                rhs = rhs + xz3;
                y = y + 1;
            }
            xz3 = xz3 + z + z + z;
            xx = xx + x + x + 1;
            x = x + 1;
        }
        if (2 < count) { return; }
        zz = zz + z + z + 1;
        z = z + 1;
    }
}
"""

# ORDERED, but halt as soon as the third hit is seen (no post-loop test), and
# use a countdown for the y loop so `y` itself is not needed: dy = 2y+1.
ORDERED_COUNTDOWN = """
global z; global x; global rem; global dy; global zz; global xx; global xz3;
global lhs; global rhs; global count; global go;
proc main() {
    go = 1; z = 1; zz = 1;
    while (0 < go) {
        count = 0; x = 1; xx = 1; xz3 = z + z + z;
        while (x <= z) {
            rem = z; dy = 3; lhs = xx + zz + 1; rhs = xz3;
            while (0 < rem) {
                if (lhs == rhs) {
                    count = count + 1;
                    if (2 < count) { return; }
                }
                lhs = lhs + dy;
                dy = dy + 2;
                rhs = rhs + xz3;
                rem = rem - 1;
            }
            xz3 = xz3 + z + z + z;
            xx = xx + x + x + 1;
            x = x + 1;
        }
        zz = zz + z + z + 1;
        z = z + 1;
    }
}
"""

VARIANTS = {
    "baseline": BASELINE,
    "flag": FLAG,
    "incr_unordered": INCR_UNORDERED,
    "ordered": ORDERED,
    "ordered_countdown": ORDERED_COUNTDOWN,
}

OPTION_SETS = {
    "": "",
    "nosort": "option no_sort_transfers;\n",
    "reljump": "option relative_jumps;\n",
    "nocfg": "option no_cfg_optimize;\n",
}


def compile_nql(name: str, src: str) -> tuple[int, str]:
    tm = os.path.join(SCRATCH, "markov", f"var_{name}.tm")
    try:
        m = compile_text(src, tm)
    except RuntimeError as e:
        return -1, str(e)
    return m.states, tm


def main() -> int:
    only = sys.argv[1] if len(sys.argv) > 1 else None
    rows = []
    for (vname, src), (oname, opts) in itertools.product(VARIANTS.items(), OPTION_SETS.items()):
        if only and vname != only:
            continue
        name = vname + ("_" + oname if oname else "")
        n, info = compile_nql(name, opts + src)
        rows.append((n if n > 0 else 10**9, name, info))
        print(f"{name:32s} {n if n > 0 else 'ERR':>5}  {info if n < 0 else ''}")
    rows.sort()
    print(f"\nbest: {rows[0][1]} = {rows[0][0]} states -> {rows[0][2]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
