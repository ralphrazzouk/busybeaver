"""The register program in *shrink-only* form, for the 2-symbol machine.

program.py's y-loop is  g += w; g -= b; w += 2  with b fixed. Put e = b - w (so e = b - 3 initially). Then the loop is

    if g == 0: hit
    if g < e: break
    g -= e;  e -= 2

and both registers only shrink. Likewise the x-loop  d += v; d -= 3z; v += 2  with c = 3z - v (c = 3z - 3 initially) becomes

    if d < c: round end
    d -= c;  c -= 2

so d and c only shrink while the x-loop runs. The only growing register in the x-loop is e0 = b - 3 = 3xz - 3, which grows by t = 3z per x. Across rounds d0 grows by 2z - 4 and z by 1.

Facts the 2-symbol layout relies on (checked below against program.py):
  * e >= 1 whenever it is used (z >= 2), so e's block never vanishes;
  * g reaches exactly 0 only via g -= e with g == e, then hits next iteration;
  * c >= 1 while the x-loop runs.

Registers at the top of the x-loop:  z, d0, h, c, d, t = 3z, e0.
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from program import run as program_run  # noqa: E402


def run(z_max: int, halt_threshold: int = 3):
    """Yield ('xtop', regs) at each x-loop top, ('hit', z, h), ('halt', z, h)."""
    z, d0 = 2, 0
    while z <= z_max:
        yield ("round", z, d0)
        h, c, d, t, e0 = 0, 3 * z - 3, d0, 3 * z, 0
        while True:                       # x-loop
            e0 += t                       # e0 = 3xz
            yield ("xtop", dict(z=z, d0=d0, h=h, c=c, d=d, t=t, e0=e0))
            g, e = d, e0 - 3              # e = b - 3
            while True:                   # y-loop
                if g == 0:
                    h += 1
                    yield ("hit", z, h)
                    if h == halt_threshold:
                        yield ("halt", z, h)
                        return
                    break
                if g < e:
                    break
                assert e >= 1
                g -= e
                e -= 2
                assert e >= 1, (z, g, e)
            if d < c:
                break
            assert c >= 1
            d -= c
            c -= 2
        z += 1
        d0 += 2 * z - 4


def main() -> int:
    z_max = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    a = [(e[1], e[2]) for e in run(z_max) if e[0] == "hit"]
    b = [(e[1], e[2]) for e in program_run(z_max) if e[0] == "hit"]
    ok = a == b
    print(f"hits agree with program.py up to z={z_max}: {ok}  ({len(a)} hits)")
    for t in (1, 2, 3):
        halt = [e for e in run(z_max, t) if e[0] == "halt"]
        print(f"threshold {t}: {'halts at z=%d' % halt[0][1] if halt else 'no halt'}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
