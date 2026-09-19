"""Find boots and half-merges for the hand-built machines in tools/hand.py.

A hand machine is designed around a seeded tape. Its rows that a long seeded run never reads are free: the boot assigns some of them (and picks a start state) so that the blank tape reaches, within a few dozen steps, a configuration the seeded run itself passes through. From there the two runs coincide, so the proof of the seeded design carries over to the blank tape.

    python tools/boot_search.py oppermann      # merges, then boot, then a long blank-tape run
    python tools/boot_search.py lemoine --no-merge

Seeds and rare-but-reachable rows (halts, underflows) are declared in SEEDS below.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hand

# start state, tape (dict pos -> 1), head, rows the seeded run may not exercise but that are reachable
SEEDS = {
    # 111 0 1 0 11: L = 3 (interval k = 3, candidates {3}), m = 1, a = 2
    "oppermann": dict(state="g0", tape="111 0 1 0 11", head=4, needed=[("Y", 0)]),
    # 11111 0 1: n = 7 with q = 1, p = 5. Both blocks grow (p to the left, q to the right), so no junk.
    "lemoine": dict(state="g0", tape="11111 0 1", head=0, needed=[("F3", 0)]),
    "legendre": dict(state="g0", tape="11 0 1 0 11", head=3, needed=[("Y", 0)]),
}


def parse_tape(s):
    return {i: 1 for i, c in enumerate(s.replace(" ", "")) if c == "1"}


def normalize(q, tape, pos):
    cells = [p for p, v in tape.items() if v]
    if not cells:
        return (q, (), pos)
    lo = min(cells)
    return (q, tuple(sorted(p - lo for p in cells)), pos - lo)


def seeded_run(M, seed, steps, target_steps=None):
    """(used rows, target configurations) from `steps` steps of the seeded run.

    Targets are the configurations of the first `target_steps` steps (default all), keyed by state as
    (cells relative to the head, rightmost cell) so that junk can be ignored (see `matches`)."""
    tape = parse_tape(seed["tape"]); q = seed["state"]; pos = seed["head"]
    used, targets = set(), {}
    for n in range(steps):
        s = tape.get(pos, 0)
        if target_steps is None or n < target_steps:
            cells = frozenset(p - pos for p, v in tape.items() if v)
            targets.setdefault(q, set()).add((cells, max(cells)))
        used.add((q, s))
        w, d, nq = M[q][s]
        tape[pos] = w; pos += 1 if d == "R" else -1
        if nq is None:
            raise RuntimeError("seeded run halted")
        q = nq
    return used, targets


def matches(targets, q, tape, pos, junk_right=None):
    """Does the configuration coincide with a target? With `junk_right` = k, cells more than k to the
    right of the target's last cell are ignored (the machine never reads them)."""
    if q not in targets:
        return False
    cells = frozenset(p - pos for p, v in tape.items() if v)
    if junk_right is None:
        return any(cells == c for c, _ in targets[q])
    return any(frozenset(x for x in cells if x <= hi + junk_right) == c for c, hi in targets[q])


def free_rows(M, used, needed):
    live = set(used) | set(needed)
    return [(q, s) for q in M for s in (0, 1) if (q, s) not in live]


def search(M, free, targets, max_steps=40, max_assign=2, starts=None, junk_right=None):
    """DFS over assignments of the free rows from the blank tape; yields (start, assignment, steps)."""
    states = list(M)
    options = [(w, d, nq) for w in (0, 1) for d in ("L", "R") for nq in states]
    free = set(free)
    found = []

    def rec(q, tape, pos, assign, n):
        if n and matches(targets, q, tape, pos, junk_right):
            found.append((assign, n)); return True
        if n >= max_steps:
            return False
        s = tape.get(pos, 0)
        if (q, s) in free and (q, s) not in assign:
            if len(assign) >= max_assign:
                return False
            for opt in options:
                a = dict(assign); a[(q, s)] = opt
                if step(q, s, tape, pos, a, n):
                    return True
            return False
        return step(q, s, tape, pos, assign, n)

    def step(q, s, tape, pos, assign, n):
        w, d, nq = assign.get((q, s), M[q][s])
        if nq is None:
            return False
        t = dict(tape); t[pos] = w
        return rec(nq, t, pos + (1 if d == "R" else -1), assign, n + 1)

    for start in (starts or states):
        found.clear()
        if rec(start, {}, 0, {}, 0):
            assign, n = found[0]
            yield start, assign, n


def with_boot(M, assign):
    out = dict(M)
    for (q, s), opt in assign.items():
        row = list(out[q]); row[s] = opt; out[q] = tuple(row)
    return out


def main(which, merge=True, run_steps=2_000_000, seed_steps=200_000, target_steps=3_000):
    seed = SEEDS[which]
    M, _ = hand.BUILDERS[which]()
    used, targets = seeded_run(M, seed, seed_steps, target_steps)
    pairs = []
    if merge:
        M2, start2, pairs = hand.merge_halves(M, seed["state"], used, seed["needed"])
        print("merges:", pairs)
        M = M2
        seed = dict(seed, state=start2)
        used, targets = seeded_run(M, seed, seed_steps, target_steps)
    free = free_rows(M, used, seed["needed"])
    print(len(M), "states; free rows:", free)
    for max_assign in (0, 1, 2, 3):
        hits = list(search(M, free, targets, max_assign=max_assign, junk_right=seed.get("junk_right")))
        if hits:
            break
    if not hits:
        print("no boot found"); return 1
    for start, assign, n in hits:
        print(f"boot: start {start}, {n} steps, rows {assign}")
    start, assign, n = hits[0]
    B = with_boot(M, assign)
    r = hand.run(B, start, run_steps)
    print("blank-tape run:", r[0], r[1])
    return 0


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    raise SystemExit(main(args[0] if args else "oppermann", merge="--no-merge" not in sys.argv))
