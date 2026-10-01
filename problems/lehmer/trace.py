"""Trace helper for the Lehmer hand machine: reachable states, and the tape at each DIV entry / round boundary."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hand_lehmer as H  # noqa: E402

M = H.build()
reach = {"BOOT"}; stack = ["BOOT"]
while stack:
    q = stack.pop()
    for w, d, t in M[q]:
        if t and t not in reach:
            reach.add(t); stack.append(t)
print(len(M), "states,", len(reach), "reachable; unreachable:", sorted(set(M) - reach))


def show(tape, pos):
    cells = sorted(p for p, v in tape.items() if v) or [pos]
    lo, hi = min(cells + [pos]) - 1, max(cells + [pos]) + 1
    return "".join(("[" + str(tape.get(p, 0)) + "]" if p == pos else str(tape.get(p, 0))) for p in range(lo, hi + 1))


steps = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
watch = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else {"TD0", "FIN", "PRIME_LEFT", "NX_L", "FDIV", "CMP_S2"}
tape = {}; q = "BOOT"; pos = 0
last = None
for n in range(steps):
    if q in watch and q != last:
        print(f"{n:7} {q:12} {show(tape, pos)}")
    last = q
    s = tape.get(pos, 0); w, d, nq = M[q][s]
    tape[pos] = w; pos += 1 if d == "R" else -1
    if nq is None:
        print(f"{n+1:7} HALT         {show(tape, pos)}"); break
    q = nq
else:
    print(f"{steps} steps, state {q}: {show(tape, pos)[:120]}")
