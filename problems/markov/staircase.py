"""Four-quantity Markov arithmetic experiment; no binary TM or state bound is claimed.

Only T, R, A, B are arithmetic quantities; the residual sign and fixed-threshold hit count are bounded control. T starts at 6 and increases by 3 each round. Initialization reuses R, A, B to construct R=z*z-1, A=3*(z*z-1), B=z+1 without multiplication or a saved square. Python's round index and optional pair coordinates are instrumentation, not additional recurrence inputs.

At conceptual coordinates (x,y), R=3xyz-x*x-y*y-z*z, A=3zy-2x-1 and B=3zx-2y+1. Starting at (1,z), R>0 discards row y by y--; R<=0 discards column x by x++, counting a zero first. Both differences are positive in the search square. A-B=(T+2)*(y-x)-2, so A<B detects the diagonal without explicit x/y bounds. Each nonhalting scan takes exactly z-1 moves. Off-diagonal roots emit both ordered orientations; diagonal roots emit one. Copies, comparisons and signed arithmetic here do not constitute a binary-tape implementation.
"""

from __future__ import annotations


def _initialize(t: int) -> tuple[int, int, int]:
    """Reuse R, A, B for setup; the caller supplies T=3z with z>=2.

    After k iterations, R=k*k, B=k+1 and A=T-3k. No square, product or quotient is computed directly.
    """
    r, a, b = 0, t, 1
    while a:
        a -= 3
        r += b
        r += b
        r -= 1
        b += 1
    r -= 1
    a = r
    a += r
    a += r
    return r, a, b


def scan(r: int, a: int, b: int, t: int, halt_threshold: int = 3, *, pair_start: tuple[int, int] | None = None):
    """Run the signed arithmetic experiment from a seed; this is not a binary TM or a state bound.

    Yield ('hit', h) and ('halt', h). An optional pair_start adds ('pair', x, y) immediately before each hit; its coordinates never control the recurrence. Seeds normally come from _initialize; synthetic seeds may test counting but are not asserted to represent Markov inputs. A positive T makes A-B strictly decrease on every move.
    """
    if halt_threshold < 1:
        raise ValueError("halt_threshold must be positive")
    h = 0
    pair = pair_start
    while True:
        if r == 0:
            if pair is not None:
                yield ("pair", *pair)
            h += 1
            yield ("hit", h)
            if h == halt_threshold:
                yield ("halt", h)
                return
            if a >= b:
                if pair is not None:
                    yield ("pair", pair[1], pair[0])
                h += 1
                yield ("hit", h)
                if h == halt_threshold:
                    yield ("halt", h)
                    return
        # Count the diagonal zero before stopping, in particular at z=2.
        if a < b:
            return
        if r > 0:
            r -= b
            a -= t
            b += 2
            if pair is not None:
                pair = (pair[0], pair[1] - 1)
        else:
            r += a
            a -= 2
            b += t
            if pair is not None:
                pair = (pair[0] + 1, pair[1])


def run(z_max: int, halt_threshold: int = 3, *, include_pairs: bool = False):
    """Yield program2-compatible round/hit/halt events for this arithmetic experiment, not a binary TM or state bound.

    Rounds cover 2..z_max inclusive. Yield ('round', z, (z-1)*(z-2)), ('hit', z, h), and ('halt', z, h); the round payload is computed from the existing quantities, not stored as a fifth quantity. include_pairs adds ('pair', z, x, y) immediately before each hit, with reflected orientations emitted consecutively rather than globally sorted. No xtop events are produced. Thresholds count ordered hits and halt immediately, including between reflected orientations.
    """
    if halt_threshold < 1:
        raise ValueError("halt_threshold must be positive")
    t = 6
    for z in range(2, z_max + 1):
        r, a, b = _initialize(t)
        yield ("round", z, r - t + 3)
        for event in scan(r, a, b, t, halt_threshold, pair_start=(1, z) if include_pairs else None):
            yield (event[0], z, *event[1:])
            if event[0] == "halt":
                return
        t += 3
