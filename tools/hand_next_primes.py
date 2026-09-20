"""Search for Oppermann / Legendre two-symbol blank-tape machines below the frozen 29-state tables, and the generator of the results: Legendre 26 (problems/legendre/machines/legendre_next26.tm) and Oppermann 28 (problems/oppermann/machines/oppermann_next28.tm). Design notes: problems/oppermann/DESIGN_next.md.

Standalone: the helpers are copies of those in tools/hand.py and tools/boot_search.py (which are frozen with the 29-state artifacts). The 18-state primality gadget (states 0..15, 18, 19 of Tm25) is read from the pinned goldbach_tm checkout when present, else from the stored problems/oppermann/machines/oppermann_hand29.tm (states g0..g19, whose rows are Tm25's except the two exits and the two free rows).

The results are the 29-state designs with states merged: from the steady state (candidates >= 4) g1 and g2 are read only on 1 (their rows on 0 are the tests of the blocks 1 and 2), g9 and Legendre's H6 only on 0, so a zero-only state can carry a one-only state's row; after g2 becomes H6, Legendre's H5 and g19 have equal rows. The remaining unread rows are the boot, found by DFS from the blank tape against the seeded steady-state run.

Machines are dicts name -> (on0, on1) with (write, dir, next); next None = halt.

    python tools/hand_next_primes.py [--emit] [--steps N] [legendre|oppermann]   # build the results, (write the .tm files,) run the blank-tape / seeded evidence
    python tools/hand_next_primes.py search [legendre|oppermann] [labels] [--bound N] [--turn-via-g2] [--extra-seeds]   # half merges x boot DFS
"""
import itertools, re, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GADGET = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19]
LEAN25 = ROOT / "resources/goldbach_tm/GoldbachTm/Tm25/TuringMachine25.lean"
STORED29 = ROOT / "problems/oppermann/machines/oppermann_hand29.tm"


# ---------------------------------------------------------------- the gadget

def tm25():
    src = LEAN25.read_text(encoding="utf-8")
    T = {}
    for m in re.finditer(r"\| ⟨\s*(\d+), _⟩, Γ\.(zero|one)\s*=> (none|some ⟨⟨\s*(\d+), by omega⟩, ⟨Turing\.Dir\.(left|right), Γ\.(zero|one)⟩⟩)", src):
        q = int(m.group(1)); s = 0 if m.group(2) == "zero" else 1
        T[(q, s)] = None if m.group(3) == "none" else (0 if m.group(6) == "zero" else 1, "L" if m.group(5) == "left" else "R", int(m.group(4)))
    return T


def read_tm(path):
    M = {}; names = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        name, rhs = line.split("=")
        f = rhs.split()
        conv = lambda w, d, n: (int(w), d, None if n == "HALT" else n)
        M[name.strip()] = (conv(*f[:3]), conv(*f[3:]))
        names.append(name.strip())
    return M, names[0]


def gadget_states():
    """The 18 gadget states as {name: (on0, on1)} with names g0..g19; exits go to 'prime' and 'comp'; the two free rows (g0 on 0, g9 on 1) are marked UNUSED."""
    if LEAN25.is_file():
        T = tm25()
        ren = {q: f"g{q}" for q in GADGET}
        ren[16] = "comp"; ren[20] = "prime"
        out = {}
        for q in GADGET:
            row = []
            for s in (0, 1):
                w, d, nq = T[(q, s)]
                row.append((w, d, ren.get(nq, f"UNUSED{nq}")))
            out[ren[q]] = tuple(row)
    else:
        S, _ = read_tm(STORED29)
        out = {f"g{q}": S[f"g{q}"] for q in GADGET}
        for q in ("g2", "g3"):
            out[q] = ((0, "L", "prime"), out[q][1])
        out["g0"] = ((1, "R", "UNUSED22"), out["g0"][1])
        out["g9"] = (out["g9"][0], (0, "R", "UNUSED21"))
    assert out["g0"][0][2] == "UNUSED22" and out["g9"][1][2] == "UNUSED21"
    return out


# ---------------------------------------------------------------- the frozen 29-state designs (reference)

def legendre29(boot=None, start="g0"):
    M = gadget_states()
    for q in ("g2", "g3"):
        M[q] = ((1, "L", "H8"), M[q][1])
    M["g9"] = (M["g9"][0], (0, "R", "g2"))
    M["comp"] = ((1, "R", "Y"), (1, "R", "comp"))
    M["Y"] = ((0, "R", None), (0, "L", "W"))
    M["W"] = ((0, "R", "g0"), (1, "L", "W"))
    M["H2"] = ((0, "R", "g0"), (0, "R", "H3"))
    M["H3"] = ((0, "R", "H4"), (1, "R", "H3"))
    M["H4"] = ((0, "R", "H5"), (1, "R", "H4"))
    M["H5"] = ((1, "R", "H6"), (1, "R", "H5"))
    M["H6"] = ((1, "L", "H7"), (1, "L", "H7"))
    M["H7"] = ((0, "L", "H8"), (1, "L", "H7"))
    M["H8"] = ((0, "L", "H9"), (1, "L", "H8"))
    M["H9"] = ((1, "R", "H2"), (1, "L", "H9"))
    M["g0"] = (boot or (1, "L", "g7"), M["g0"][1])
    return M, start


def oppermann29(boot=None, start="H5"):
    M = gadget_states()
    for q in ("g2", "g3"):
        M[q] = ((1, "L", "H8"), M[q][1])
    M["g9"] = (M["g9"][0], (0, "R", "g18"))
    M["comp"] = ((1, "R", "Y"), (1, "R", "comp"))
    M["Y"] = ((0, "R", None), (0, "L", "W"))
    M["W"] = ((0, "R", "g0"), (1, "L", "W"))
    M["H2"] = ((0, "R", "g0"), (1, "R", "H2b"))
    M["H2b"] = ((0, "R", "g0"), (0, "R", "H3"))
    M["H3"] = ((0, "R", "H4"), (1, "R", "H3"))
    M["H4"] = ((0, "R", "H5"), (1, "R", "H4"))
    M["H5"] = ((1, "L", "H7"), (1, "R", "H5"))
    M["H7"] = ((0, "L", "H8"), (1, "L", "H7"))
    M["H8"] = ((0, "L", "H9"), (1, "L", "H8"))
    M["H9"] = ((1, "R", "H2"), (1, "L", "H9"))
    M["g0"] = (boot or (0, "L", "g5"), M["g0"][1])
    return M, start


# ---------------------------------------------------------------- simulation helpers

def parse_tape(s):
    return {i: 1 for i, c in enumerate(s.replace(" ", "")) if c == "1"}


def run(M, start, steps, tape=None, pos=0, watch=None):
    tape = dict(tape or {}); q = start; n = 0
    while n < steps:
        if watch: watch(n, q, tape, pos)
        w, d, nq = M[q][tape.get(pos, 0)]
        tape[pos] = w; pos += 1 if d == "R" else -1; n += 1
        if nq is None: return ("halt", n, tape, pos)
        q = nq
    return ("running", n, tape, pos)


def emit(M, start, path):
    names = [start] + [n for n in M if n != start]
    lines = []
    for n in names:
        row = []
        for w, d, nq in M[n]:
            row += [str(w), d, "HALT" if nq is None else nq]
        lines.append(f"{n} = " + " ".join(row))
    Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8")
    return len(names)


def seeded_run(M, seed, steps, target_steps=None):
    """(used rows, target configurations) from `steps` steps of the seeded run (tools/boot_search.py)."""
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
    if q not in targets:
        return False
    cells = frozenset(p - pos for p, v in tape.items() if v)
    if junk_right is None:
        return any(cells == c for c, _ in targets[q])
    return any(frozenset(x for x in cells if x <= hi + junk_right) == c for c, hi in targets[q])


def free_rows(M, used, needed):
    live = set(used) | set(needed)
    return [(q, s) for q in M for s in (0, 1) if (q, s) not in live]


def search(M, free, targets, max_steps=40, max_assign=2, starts=None, junk_right=None, first_only=True):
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


def apply_merges(M, start, pairs):
    """Merge (zero_only, one_only) state pairs: one state carrying the live row of each."""
    ren = {}
    out = dict(M)
    for a, b in pairs:
        out[a] = (M[a][0], M[b][1])
        ren[b] = a
        del out[b]
    fix = lambda t: (t[0], t[1], ren.get(t[2], t[2]))
    return {q: (fix(r[0]), fix(r[1])) for q, r in out.items()}, ren.get(start, start)


def half_states(M, used, needed=()):
    live = set(used) | set(needed)
    zero_only = [q for q in M if (q, 0) in live and (q, 1) not in live]
    one_only = [q for q in M if (q, 1) in live and (q, 0) not in live]
    return zero_only, one_only


# ---------------------------------------------------------------- long-bound boot search (undo-based DFS)

def boot_dfs(M, free, targets, max_steps=300, max_assign=2, starts=None, first_only=True, log=None):
    """DFS over assignments of the free rows from the blank tape (explicit stack, so max_steps may exceed the recursion limit).

    The run is deterministic between free-row choices, so a branch is a straight run until the head reads an unassigned free row; there every option is tried in turn. Prunes exact configuration repeats (an infinite loop), halts, and any option that makes the head run off over blank tape in one state. Yields (start, assignment, steps) for every start state that can reach a target configuration of the seeded run."""
    states = list(M)
    options = [(w, d, nq) for w in (0, 1) for d in ("L", "R") for nq in states]
    free = set(free)
    by_state = {q: {c for c, _ in cs} for q, cs in targets.items()}

    def key(tape, pos):
        return frozenset(p - pos for p, v in tape.items() if v)

    def straight(q, tape, pos, assign, n):
        """Run until a target, a repeat, a halt, the bound, or an unassigned free row. Returns (kind, q, tape, pos, n)."""
        seen = set()
        while True:
            if n:
                k = key(tape, pos)
                if q in by_state and k in by_state[q]:
                    return "hit", q, tape, pos, n
                if (q, k) in seen:
                    return "loop", q, tape, pos, n
                seen.add((q, k))
            if n >= max_steps:
                return "bound", q, tape, pos, n
            s = tape.get(pos, 0)
            if (q, s) in free and (q, s) not in assign:
                return "free", q, tape, pos, n
            w, d, nq = assign.get((q, s), M[q][s])
            if nq is None:
                return "halt", q, tape, pos, n
            if w:
                tape[pos] = 1
            else:
                tape.pop(pos, None)
            pos += 1 if d == "R" else -1
            q = nq; n += 1

    def explore(start):
        stack = [(start, {}, 0, {}, 0)]
        while stack:
            q, tape, pos, assign, n = stack.pop()
            kind, q, tape, pos, n = straight(q, dict(tape), pos, assign, n)
            if kind == "hit":
                return assign, n
            if kind != "free" or len(assign) >= max_assign:
                continue
            s = tape.get(pos, 0)
            for opt in reversed(options):
                w, d, nq = opt
                if s == 0 and w == 0 and nq == q:
                    continue                     # runs off over blank tape
                a = dict(assign); a[(q, s)] = opt
                stack.append((q, tape, pos, a, n))
        return None

    for start in (starts or states):
        if log:
            log(start)
        r = explore(start)
        if r:
            assign, n = r
            yield start, assign, n


def all_pairings(zero_only, one_only, k):
    """All ways to merge k disjoint (zero_only, one_only) pairs."""
    for zs in itertools.combinations(zero_only, k):
        for os_ in itertools.permutations(one_only, k):
            yield list(zip(zs, os_))


# ---------------------------------------------------------------- the search: half merges over the steady state

# Seeds of the steady state: the first interval all of whose candidates are >= 4. Inside a test of a block of length >= 4 the gadget never reads g1 on 0 (that row is the test of the block 1) or g2 on 0 (the block 2; every prime exit from length 3 on is g3's), so from these seeds on g0, g1 and g2 are one-only states, g9 (and Legendre's H6) zero-only, and the unused rows are free for the boot.
#   legendre  1^B 0 1^m 0 1^a, B = n + 1, m + a + 1 = (n + 1)^2:  n = 2, m = 4 (the extra candidate), a = 4 -> tests 4 5 [prime] 9 10 11 [prime] 16 ...
#   oppermann 1^L 0 1^m 0 1^a, L = k, m + a + 1 = floor((k+1)^2/4):  k = 4, m = 4, a = 1 -> tests 4 5 [prime] 6 7 [prime] 9 10 11 [prime] 12 13 [prime] 16 ...
SEEDS = {
    "legendre": dict(state="g0", tape="111 0 1111 0 1111", head=4, first=4),
    "oppermann": dict(state="g0", tape="1111 0 1111 0 1", head=5, first=4),
}
NEEDED = [("Y", 0)]                       # the halt
DESIGNS = {"legendre": legendre29, "oppermann": oppermann29}


def base(problem, turn_via_g2=False):
    """The 29-state design with the boot rows blanked (g0 on 0 and g9 on 1 unused).

    turn_via_g2 (Oppermann): H5 appends its cell and steps right into g2, whose row on 0 (the test of the block 2, never read from candidate 4 on) steps back left into H7. Same tape effect as H5's own turn, two steps longer, and H5 = (1 R g2, 1 R H5) is then g19's row: the two states are equivalent."""
    M, start = DESIGNS[problem]()
    M["g0"] = ((1, "R", "UNUSED22"), M["g0"][1])
    M["g9"] = (M["g9"][0], (0, "R", "UNUSED21"))
    if turn_via_g2:
        assert problem == "oppermann" and M["H5"] == ((1, "L", "H7"), (1, "R", "H5"))
        M["H5"] = ((1, "R", "g2"), (1, "R", "H5"))
        M["g2"] = ((0, "L", "H7"), M["g2"][1])
    return M


def merge_equal(M, start, pairs):
    """Merge (keep, drop) pairs of states whose rows are identical once drop is renamed to keep."""
    ren = {d: k for k, d in pairs}
    fix = lambda t: (t[0], t[1], ren.get(t[2], t[2]))
    out = {q: (fix(r[0]), fix(r[1])) for q, r in M.items()}
    for k, d in pairs:
        assert out[k] == out[d], (k, d, out[k], out[d])
        del out[d]
    return out, ren.get(start, start)


def equal_states(M):
    """Pairs (a, b) of distinct states with identical rows once b is renamed to a (self-loops included); one round, enough here."""
    out = []
    for a, b in itertools.combinations(M, 2):
        fix = lambda t: (t[0], t[1], a if t[2] == b else t[2])
        if M[a] == (fix(M[b][0]), fix(M[b][1])):
            out.append((a, b))
    return out


def compatible_pairs(M, used):
    """Pairs (a, b) of states that agree (b renamed to a) on every row both of them read in the steady state; a keeps its rows, b's rows fill a's unread ones."""
    out = []
    for a, b in itertools.combinations(M, 2):
        fix = lambda t: (t[0], t[1], a if t[2] == b else t[2])
        ok = all(M[a][s] == fix(M[b][s]) for s in (0, 1) if (a, s) in used and (b, s) in used)
        if ok:
            out.append((a, b))
    return out


def merge_compatible(M, start, used, a, b):
    """Merge b into a: on each symbol a's row if a reads it, else b's row (renamed)."""
    fix = lambda t: (t[0], t[1], a if t[2] == b else t[2])
    out = dict(M)
    out[a] = tuple(M[a][s] if (a, s) in used else fix(M[b][s]) for s in (0, 1))
    del out[b]
    out = {q: (fix(r[0]), fix(r[1])) for q, r in out.items()}
    used = {(a if q == b else q, s) for q, s in used}
    return out, (a if start == b else start), used


def variants(problem, ks=(1, 2), turn_via_g2=False):
    """(label, merged machine, seed) for every merge of k disjoint (zero-only, one-only) pairs of the steady state, then every merge of states left with identical rows."""
    M = base(problem, turn_via_g2)
    seed = SEEDS[problem]
    used, _ = seeded_run(M, seed, 3_000_000, 0)
    zero_only, one_only = half_states(M, used, NEEDED)
    for k in ks:
        for pairs in all_pairings(zero_only, one_only, k):
            Mk, s = apply_merges(M, "g0", pairs)
            label = "+".join(f"{a}{b}" for a, b in pairs)
            yield label, Mk, dict(seed, state=s)
            eq = equal_states(Mk)
            if eq:
                Me, s = merge_equal(Mk, s, eq)
                yield label + "+" + "+".join(f"{a}={b}" for a, b in eq), Me, dict(seed, state=s)


def tested_blocks(M, start, steps, entries=(("g0", 1),), tape=None, pos=0):
    """Lengths of the blocks whose primality test begins within `steps` steps (an entry row read) and the run result."""
    got = []
    entries = set(entries)

    def watch(n, q, tape, pos):
        if (q, tape.get(pos, 0)) in entries:
            lo = hi = pos
            while tape.get(lo - 1, 0): lo -= 1
            while tape.get(hi + 1, 0): hi += 1
            got.append(hi - lo + 1)
    return got, run(M, start, steps, tape, pos, watch)


def reference_walk(problem, first, k_max=400):
    """Blocks tested from candidate `first` on: per interval its left end (the extra candidate) and the candidates up to the first prime."""
    if problem == "legendre":
        ends = [(n + 1) ** 2 for n in range(1, k_max)]
    else:
        ends = [k * k // 4 for k in range(3, k_max)]
    is_prime = lambda p: p >= 2 and all(p % d for d in range(2, p))
    seq = []
    for lo, hi in zip(ends, ends[1:]):
        seq.append(lo)
        for c in range(lo + 1, hi):
            seq.append(c)
            if is_prime(c):
                break
        else:
            raise AssertionError(f"no prime in ({lo}, {hi})")
    return seq[seq.index(first):]


def clean_boot(problem, M, start, seed, steps=2_000_000, max_prefix=3):
    """The blank-tape tested blocks are the reference walk from the seed's first candidate after at most `max_prefix` boot tests: (prefix or None, first tests).

    A boot may test a block or two before joining the seeded run (the 29-state Oppermann tests 3 first); those tests are a finite prefix of the run that visibly does not halt, and the intervals they belong to (Legendre n = 1, Oppermann k = 3) are good by inspection."""
    exp = reference_walk(problem, seed["first"])
    got, r = tested_blocks(M, start, steps, entries=[(seed["state"], 1)])
    if r[0] != "running" or len(got) < 24:
        return None, got[:12]
    for i in range(max_prefix + 1):
        if got[i:] == exp[: len(got) - i]:
            return got[:i], got[:12]
    return None, got[:12]


# Earlier-interval seeds whose runs reach the steady state without reading a merged row (they test 3, a prime, then fill): extra boot targets.
EXTRA_SEEDS = {
    "legendre": [dict(state="g0", tape="11 0 111", head=3)],
    "oppermann": [dict(state="g0", tape="111 0 111", head=4)],
}


def boot_search(problem, M, seed, bounds=((150, 3), (600, 3)), seed_steps=2_000_000, target_steps=40_000, log=print, extra=False):
    """Escalating boot DFS over the variant's free rows; returns [(start, assign, steps)] of the first bound with hits."""
    used, targets = seeded_run(M, seed, seed_steps, target_steps)
    if extra:
        for e in EXTRA_SEEDS[problem]:
            e = dict(e, state=seed["state"])
            u2, t2 = seeded_run(M, e, 20_000, 20_000)
            assert not (set(u2) - set(used) - set(NEEDED)), ("extra seed reads new rows", set(u2) - set(used))
            for q, cs in t2.items():
                targets.setdefault(q, set()).update(cs)
    free = free_rows(M, used, NEEDED)
    log(f"  {len(M)} states, free rows {free}")
    for max_steps, max_assign in bounds:
        for k in range(0, min(max_assign, len(free)) + 1):
            t0 = time.time()
            hits = list(boot_dfs(M, free, targets, max_steps=max_steps, max_assign=k))
            log(f"  max_steps={max_steps} max_assign={k}: {len(hits)} hits ({time.time() - t0:.0f}s)")
            if hits:
                return hits, free
    return [], free


def search_all(problems=("legendre", "oppermann"), ks=(1, 2), only=None, turn_via_g2=False, bounds=((150, 3), (600, 3)), extra=False):
    results = []
    for problem in problems:
        for label, M, seed in variants(problem, ks, turn_via_g2 and problem == "oppermann"):
            if only and label not in only:
                continue
            print(f"== {problem} {label}", flush=True)
            hits, free = boot_search(problem, M, seed, bounds, extra=extra)
            for st, assign, n in hits:
                B = with_boot(M, assign)
                prefix, first = clean_boot(problem, B, st, seed)
                print(f"  boot: start {st}, {n} steps, rows {assign}  boot tests={prefix} {first}", flush=True)
                results.append((problem, label, st, assign, n, prefix))
    return results


# ---------------------------------------------------------------- the results

# Legendre 26: g9 (zero-only) carries g1's row on 1, H6 (zero-only) carries g2's row on 1; then H5 = (1 R H6, 1 R H5) and g19 = (1 R H6, 1 R g19) are the same state (the second append reads what the gadget's g2 reads: the cell after a freshly written 1, 0 -> turn, 1 -> g3). The one free row g0 on 0 is the boot (64 steps from the blank tape in g18 to a configuration of the steady-state run; the boot tests the block 3 on the way, a prime).
# Oppermann 28: g9 carries g1's row on 1; the free rows g0 on 0 and g2 on 0 are the boot (57 steps from the blank tape in g18, no test before the steady state).
FINAL = {
    "legendre": dict(pairs=[("g9", "g1"), ("H6", "g2")], equal=[("g19", "H5")], start="g18", boot={("g0", 0): (0, "L", "H9")}, boot_steps=64, boot_tests=[3]),
    "oppermann": dict(pairs=[("g9", "g1")], equal=[], start="g18", boot={("g2", 0): (0, "L", "H3"), ("g0", 0): (0, "L", "g5")}, boot_steps=57, boot_tests=[]),
}


def final(problem):
    """(M, start, seed) of the result for `problem`."""
    f = FINAL[problem]
    M, s = apply_merges(base(problem), "g0", f["pairs"])
    M, s = merge_equal(M, s, f["equal"])
    assert s == "g0"
    return with_boot(M, f["boot"]), f["start"], SEEDS[problem]


def out_path(problem, n_states):
    return ROOT / f"problems/{problem}/machines/{problem}_next{n_states}.tm"


def seeded_interval(M, L, m, a, steps=5_000_000, exit_state="H8"):
    """Run 1^L 0 1^m 0 1^a from g0 on m until the halt or the prime exit (H8 after the fill): (halted, tape, steps)."""
    tape = parse_tape("1" * L + "0" + "1" * m + "0" + "1" * a); pos = L + 1; q = "g0"; n = 0
    while q != exit_state:
        w, d, nq = M[q][tape.get(pos, 0)]
        tape[pos] = w; pos += 1 if d == "R" else -1; n += 1
        if nq is None:
            return True, tape, n
        q = nq
        assert n < steps, "seeded run too long"
    return False, tape, n


def evidence(problem, M, start, seed, steps=20_000_000):
    """Blank-tape walk against the reference (after the boot's own tests), seeded intervals, and the run length; prints and asserts."""
    f = FINAL[problem]
    got, r = tested_blocks(M, start, steps)
    exp = reference_walk(problem, seed["first"])
    k = len(f["boot_tests"])
    assert r[0] == "running" and got[:k] == f["boot_tests"] and got[k:] == exp[: len(got) - k], got[:20]
    assert got[-1] >= 250 or steps < 20_000_000, (got[-1], "raise --steps")
    print(f"{problem} {len(M)}: blank tape {r[1]:,} steps, {len(got)} tests = boot tests {got[:k]} + reference walk from {seed['first']} through {got[-1]}")
    # seeded intervals: 1^L 0 1^m 0 1^a; no prime among m..m+a halts, a prime runs to the fill with L untouched
    is_prime = lambda p: p >= 2 and all(p % d for d in range(2, p))
    for L, m, a in [(5, 24, 3), (5, 24, 4), (5, 24, 5), (6, 90, 6), (6, 90, 7), (4, 4, 0), (4, 5, 0), (7, 114, 12), (7, 114, 13)]:
        halts, tape, n = seeded_interval(M, L, m, a)
        assert halts == (not any(is_prime(c) for c in range(m, m + a + 1))), (L, m, a)
        if not halts:
            assert all(tape.get(p, 0) for p in range(L + 1, L + 1 + m + a + 1)) and all(tape.get(p, 0) for p in range(L)) and not tape.get(L, 0)
    print(f"{problem} {len(M)}: seeded intervals: halt iff no prime among the candidates; the fill is m + a + 1 with L untouched")


def main(argv):
    if "search" in argv:
        args = [a for a in argv if a in DESIGNS]
        rest = argv[argv.index("search") + 1:]
        bounds = ((150, 3), (600, 3), (int(rest[rest.index("--bound") + 1]), 3)) if "--bound" in rest else ((150, 3), (600, 3))
        skip = {rest[rest.index("--bound") + 1]} if "--bound" in rest else set()
        only = [a for a in rest if a not in DESIGNS and not a.startswith("--") and a not in skip]
        search_all(args or ("legendre", "oppermann"), only=only or None, turn_via_g2="--turn-via-g2" in argv, bounds=bounds, extra="--extra-seeds" in argv)
        return 0
    steps = int(argv[argv.index("--steps") + 1]) if "--steps" in argv else 60_000_000
    problems = [a for a in ("legendre", "oppermann") if a in argv or not any(p in argv for p in DESIGNS)]
    if "--emit" in argv:
        for problem in problems:
            M, start, _ = final(problem)
            path = out_path(problem, len(M))
            print("emit", path, emit(M, start, path))
    for problem in problems:
        M, start, seed = final(problem)
        evidence(problem, M, start, seed, steps)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
