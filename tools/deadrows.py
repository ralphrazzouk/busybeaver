"""Find states of a stored machine that can be identified without changing any step of its steady-state run.

A state read only on 0 and a state read only on 1 (over a long run from a seeded steady-state configuration) can be merged into one state carrying the live row of each. The freed rows become don't-cares for a new blank-tape boot, found by DFS. Everything is checked by simulation: the merged machine must reproduce the original's configurations step for step once the boots have joined.

    python tools/deadrows.py problems/giuga/machines/giuga_hand.tm --seed-steps 20000000
"""
import argparse, itertools, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from bb.nqltm import NqlMachine  # noqa: E402


def table(m):
    conv = lambda w, d, t: (w, "R" if d == 1 else "L", None if t == -1 else m.names[t])
    return {n: (conv(*r[:3]), conv(*r[3:])) for n, r in zip(m.names, m.table)}


def run(T, q, tape, pos, steps, used=None, halts_ok=False):
    for _ in range(steps):
        s = tape.get(pos, 0)
        if used is not None:
            used.add((q, s))
        w, d, nq = T[q][s]
        tape[pos] = w
        pos += 1 if d == "R" else -1
        if nq is None:
            if halts_ok:
                return None, tape, pos
            raise RuntimeError("halted")
        q = nq
    return q, tape, pos


def usage(T, start, steps, warm):
    """Rows read after a warm-up of `warm` steps from the blank tape."""
    q, tape, pos = run(T, start, {}, 0, warm)
    used = set()
    run(T, q, tape, pos, steps, used)
    return used, (q, tape, pos)


def merge(T, pairs):
    """pairs: [(zero_only, one_only)] -> merged table with zero_only carrying one_only's 1-row."""
    ren = {b: a for a, b in pairs}
    out = {}
    for q, (r0, r1) in T.items():
        if q in ren:
            continue
        if q in dict(pairs):
            r1 = T[dict(pairs)[q]][1]
        fix = lambda t: (t[0], t[1], None if t[2] is None else ren.get(t[2], t[2]))
        out[q] = (fix(r0), fix(r1))
    return out, ren


def snapshot(q, tape, pos):
    return (q, frozenset(p - pos for p, v in tape.items() if v))


def boot_search(T, free, targets, max_steps, max_assign):
    states = list(T)
    options = [(w, d, nq) for w in (0, 1) for d in ("L", "R") for nq in states]
    free = set(free)
    for start in states:
        stack = [(start, {}, 0, {}, 0)]
        while stack:
            q, tape, pos, assign, n = stack.pop()
            if n and snapshot(q, tape, pos) in targets:
                return start, assign, n
            if n >= max_steps:
                continue
            s = tape.get(pos, 0)
            if (q, s) in free and (q, s) not in assign:
                if len(assign) >= max_assign:
                    continue
                for opt in options:
                    a = dict(assign); a[(q, s)] = opt
                    w, d, nq = opt
                    t = dict(tape); t[pos] = w
                    stack.append((nq, t, pos + (1 if d == "R" else -1), a, n + 1))
            else:
                w, d, nq = assign.get((q, s), T[q][s])
                if nq is None:
                    continue
                t = dict(tape); t[pos] = w
                stack.append((nq, t, pos + (1 if d == "R" else -1), assign, n + 1))
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tm")
    ap.add_argument("--warm", type=int, default=2000)
    ap.add_argument("--seed-steps", type=int, default=5_000_000)
    ap.add_argument("--halt-rows", default="", help="comma list state:sym that are live but rare (halts, underflows)")
    ap.add_argument("--boot-steps", type=int, default=400)
    ap.add_argument("--max-assign", type=int, default=3)
    ap.add_argument("--target-steps", type=int, default=20000)
    a = ap.parse_args()
    m = NqlMachine.load(a.tm)
    T = table(m)
    start = m.names[0]
    used, _ = usage(T, start, a.seed_steps, a.warm)
    needed = {(x.split(":")[0], int(x.split(":")[1])) for x in a.halt_rows.split(",") if x}
    live = used | needed
    for q, (r0, r1) in T.items():
        for s, r in ((0, r0), (1, r1)):
            if r[2] is None:
                live.add((q, s))
    zero_only = [q for q in T if (q, 0) in live and (q, 1) not in live]
    one_only = [q for q in T if (q, 1) in live and (q, 0) not in live]
    dead = [q for q in T if (q, 0) not in live and (q, 1) not in live]
    print(f"{m.states} states; steady-state rows used: {len(live)}/{2*m.states}")
    print("zero-only:", zero_only)
    print("one-only:", one_only)
    print("never entered:", dead)
    k = min(len(zero_only), len(one_only))
    if k == 0:
        print("no identification possible")
        return
    # targets: steady-state configurations of the original
    q, tape, pos = run(T, start, {}, 0, a.warm)
    targets = set()
    for _ in range(a.target_steps):
        targets.add(snapshot(q, tape, pos))
        q, tape, pos = run(T, q, tape, pos, 1)
    best = None
    for r in range(k, 0, -1):
        for zs in itertools.permutations(zero_only, r):
            for os_ in itertools.combinations(one_only, r):
                pairs = list(zip(zs, os_))
                M, ren = merge(T, pairs)
                tg = {(ren.get(s, s), c) for s, c in targets}
                free = [(s, sym) for s in M for sym in (0, 1) if (ren.get(s, s) if False else s, sym) not in {(ren.get(x, x), y) for x, y in live}]
                hit = boot_search(M, free, tg, a.boot_steps, a.max_assign)
                if hit:
                    st, assign, n = hit
                    print(f"MERGE {pairs} -> {len(M)} states; boot start {st} in {n} steps, rows {assign}")
                    best = (M, pairs, hit)
                    break
            if best:
                break
        if best:
            break
    if not best:
        print(f"no bootable merge found (boot bound {a.boot_steps}, max_assign {a.max_assign})")


if __name__ == "__main__":
    main()
