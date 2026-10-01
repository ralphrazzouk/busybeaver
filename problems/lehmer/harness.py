"""Seeded-tape harness for the Lehmer hand machine: run one routine from an exact entry configuration to an exit state."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hand_lehmer as H  # noqa: E402

M = H.build()


def parse(spec):
    """'11 0 1 0 1 0 110' -> {pos: 1}; spaces are ignored; cell 0 is the first char."""
    return {i: 1 for i, c in enumerate(spec.replace(" ", "")) if c == "1"}


def show(tape, pos, lo=None, hi=None):
    cells = [p for p, v in tape.items() if v]
    lo = min(cells + [pos]) - 1 if lo is None else lo
    hi = max(cells + [pos]) + 1 if hi is None else hi
    return "".join(("[" + str(tape.get(p, 0)) + "]" if p == pos else str(tape.get(p, 0))) for p in range(lo, hi + 1))


def run(state, tape, pos, until, limit=100000, trace=False):
    """Run from (state, tape, pos) until the state is in `until` (checked before each step). Returns (state, tape, pos, steps)."""
    tape = dict(tape); n = 0
    while state not in until:
        if trace:
            print(f"{n:5} {state:12} {show(tape, pos)}")
        s = tape.get(pos, 0); w, d, nq = M[state][s]
        tape[pos] = w; pos += 1 if d == "R" else -1; n += 1
        if nq is None:
            return "HALT", tape, pos, n
        state = nq
        if n >= limit:
            raise RuntimeError(f"limit in {state}: {show(tape, pos)}")
    return state, tape, pos, n


def ones(tape):
    return sorted(p for p, v in tape.items() if v)
