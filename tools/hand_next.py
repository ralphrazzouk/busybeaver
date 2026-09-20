"""Lemoine below 31 states: a cheaper NEXT around the 18-state primality gadget (standalone; tools/hand.py is frozen and not imported).

Same tape and pair order as the verified 31-state machine (tools/hand.py lemoine): 1^p 0 1^q with p + 2q = n, q = 2, 3, ... and p down by 2; p is tested first, then q. Two changes:

1. No PR state. The gadget's prime exit steps right into g0 itself: on 1 (q's first cell) g0's own move starts q's test; on 0 (the blank beyond q) both were prime and g0 on 0 -- the row the 31-state boot used -- starts NEXT.
2. NEXT is the composite action run backwards ("unfail") until q is exhausted, instead of a destructive double copy of q. Unfail: erase q's first cell, fill the old separator, append one cell to p's left, i.e. (p, q) -> (p + 2, q - 1), which keeps n = p + 2q. After q iterations the tape is one block 1^n; the exhaustion branch writes one cell two to its right and hands over to the composite path (fill the gap, erase p's last and first cells): 1^(n-2) 0 11, i.e. n + 2 with q = 2. Four states (U1 U2 U3a U3) plus two (Z1 Z2) to walk from the exit position, two cells right of q, back to q's first cell. 30 states as designed; Z1 (only read on 0) or U3a (only read on 0) merges with CR (only read on 1): 29.

    python tools/hand_next.py --emit            # write problems/lemoine/machines/lemoine_next29.tm and run the blank-tape / seeded evidence
    python tools/hand_next.py --search [variants]   # seeded checks of the design, then boot searches over the variants (default: 28a 28b 29c 29d 30)
"""
import re, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GADGET = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19]
LEAN_SRC = ROOT / "resources/goldbach_tm/GoldbachTm/Tm25/TuringMachine25.lean"
STORED31 = ROOT / "problems/lemoine/machines/lemoine_hand31.tm"


# ---------------------------------------------------------------- gadget (copied from tools/hand.py, plus a fallback)

def tm25():
    src = LEAN_SRC.read_text(encoding="utf-8")
    T = {}
    for m in re.finditer(r"\| ⟨\s*(\d+), _⟩, Γ\.(zero|one)\s*=> (none|some ⟨⟨\s*(\d+), by omega⟩, ⟨Turing\.Dir\.(left|right), Γ\.(zero|one)⟩⟩)", src):
        q = int(m.group(1)); s = 0 if m.group(2) == "zero" else 1
        T[(q, s)] = None if m.group(3) == "none" else (0 if m.group(6) == "zero" else 1, "L" if m.group(5) == "left" else "R", int(m.group(4)))
    return T


def gadget_states():
    """The 18 gadget states as {name: (on0, on1)} named g0..g19; exits go to 'prime' and 'comp'; the two free rows go to UNUSED*."""
    if LEAN_SRC.is_file():
        T = tm25()
        ren = {q: f"g{q}" for q in GADGET}
        ren[16] = "comp"; ren[20] = "prime"
        out = {}
        for q in GADGET:
            out[ren[q]] = tuple((w, d, ren.get(nq, f"UNUSED{nq}")) for w, d, nq in (T[(q, s)] for s in (0, 1)))
    else:
        # the gadget rows of the verified 31-state table, with the Lemoine exits undone (g2/g3 on 0 -> prime, g0 on 0 and g9 on 1 free)
        out = {}
        for q, rows in load_tm(STORED31).items():
            if re.fullmatch(r"g\d+", q):
                out[q] = rows
        out["g2"] = ((0, "R", "prime"), out["g2"][1])
        out["g3"] = ((0, "R", "prime"), out["g3"][1])
        out["g0"] = ((0, "R", "UNUSED22"), out["g0"][1])
        out["g9"] = (out["g9"][0], (0, "R", "UNUSED21"))
    assert len(out) == 18
    assert out["g0"][0][2] == "UNUSED22" and out["g9"][1][2] == "UNUSED21"
    return out


def load_tm(path):
    M = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        name, rhs = line.split("=")
        t = rhs.split()
        conv = lambda w, d, nq: (int(w), d, None if nq == "HALT" else nq)
        M[name.strip()] = (conv(*t[0:3]), conv(*t[3:6]))
    return M


# ---------------------------------------------------------------- the design

def lemoine_next(boot=None, keep_pr=False, fill_first=False, q1=False):
    """30 states as designed: gadget (18) + composite path comp CL CR CR2 F2 F3 + NEXT Z1 Z2 U1 U2 U3a U3.

    keep_pr: the 31-state machine's prime exit through PR instead of g0 (31 states as designed, g0 on 0 free for a boot).
    fill_first: U1 fills the old separator on its way right, before U2 erases q's first cell; the exhaustion then finds one cell too many and V (only read on 1) steps over it into CL. U3a disappears; V can merge with Z1.
    q1 (with fill_first): no V either: the exhaustion hands the block 1^(n+2) to comp, whose p-tested composite path makes 1^n 0 1, i.e. n + 2 with q := 1 instead of 2 (an extra, always failing pair per n: reference.tests(n, 1)). 29 as designed."""
    M = gadget_states()
    for q in ("g2", "g3"):
        assert M[q][0][2] == "prime"
        M[q] = ((0, "R", "PR" if keep_pr else "g0"), M[q][1])   # prime exit: step right; read q's first cell (test q) or the blank after q (both prime)
    M["g9"] = (M["g9"][0], (0, "R", "g2"))            # unreachable inside the test; free for the boot
    if keep_pr:
        M["PR"] = ((0, "L", "Z1"), (1, "R", "g1"))
    else:
        M["g0"] = ((0, "L", "Z1"), M["g0"][1])        # both prime -> NEXT, two cells right of q's last cell
    # composite exit (as in the 31-state machine): q += 1, p -= 2, enter the test on p; HALT if p was 1
    M["comp"] = ((1, "L", "CL"), (1, "L", "comp"))    # left to the block's left neighbour; fill it
    M["CL"] = ((0, "R", "CR"), (0, "L", "F2"))        # 1: p's last cell (q tested): erase it, the separator moved left. 0: p tested
    M["CR"] = ((0, "R", "CR2"), (0, "R", "CR2"))      # undo the fill left of p  (on0 free)
    M["CR2"] = ((1, "L", "CL"), (1, "R", "CR2"))      # over p to the separator; fill it, then CL erases p's last cell
    M["F2"] = ((0, "R", "F3"), (1, "L", "F2"))        # left over p to the blank
    M["F3"] = ((0, "R", None), (0, "R", "g0"))        # erase p's first cell; p was 1 (nothing left): HALT
    # NEXT: back to q's first cell, then unfail (p, q) -> (p + 2, q - 1) until q is exhausted
    M["Z1"] = ((0, "L", "Z2"), (0, "L", "Z2"))        # over the blank right of q  (on1 free)
    if fill_first:
        M["Z2"] = ((1, "R", "U2"), (1, "L", "Z2"))    # left over q to the separator: fill it, step onto q's first cell
        if q1:
            M["U2"] = ((1, "L", "comp"), (0, "L", "U3"))  # 0: q exhausted, tape 1^(n+1): write one more; comp's p-tested path (fill, undo, walk right, separate the last cell, erase the first) leaves 1^n 0 1
        else:
            M["U2"] = ((1, "L", "V"), (0, "L", "U3"))     # 1: erase q's first cell (the new separator). 0: q exhausted, tape 1^(n+1): write a cell one to the right; V steps back over the extra cell into CL, which erases p's last cell, F3 its first: 1^(n-2) 0 11
            M["V"] = ((1, "L", "CL"), (1, "L", "CL"))     # (on0 free)
        M["U3"] = ((1, "R", "U1"), (1, "L", "U3"))    # left over p; append one
        M["U1"] = ((1, "R", "U2"), (1, "R", "U1"))    # right over p to the separator: fill it, onto q's first cell
    else:
        M["Z2"] = ((0, "R", "U2"), (1, "L", "Z2"))    # left over q to the separator, step onto q's first cell
        M["U2"] = ((1, "L", "comp"), (0, "L", "U3a"))  # 1: erase q's first cell. 0: q exhausted, tape 1^n: write a cell two to the right; comp fills the gap and the composite action erases p's last and first cells: 1^(n-2) 0 11
        M["U3a"] = ((1, "L", "U3"), (1, "L", "U3"))   # fill the old separator  (on1 free)
        M["U3"] = ((1, "R", "U1"), (1, "L", "U3"))    # left over p; append one
        M["U1"] = ((0, "R", "U2"), (1, "R", "U1"))    # right over p to the new separator, onto q's first cell
    if boot:
        for (q, s), opt in boot.items():
            row = list(M[q]); row[s] = opt; M[q] = tuple(row)
    return M


def lemoine_next_q1():
    return lemoine_next(fill_first=True, q1=True)


# ---------------------------------------------------------------- helpers copied from tools/hand.py

def merge_halves(M, start, used, needed=()):
    live = set(used) | set(needed)
    zero_only = [q for q in M if (q, 0) in live and (q, 1) not in live]
    one_only = [q for q in M if (q, 1) in live and (q, 0) not in live]
    ren = {}
    out = dict(M)
    for a, b in zip(zero_only, one_only):
        out[a] = (M[a][0], M[b][1])
        ren[b] = a
        del out[b]
    fix = lambda t: (t[0], t[1], ren.get(t[2], t[2]))
    out = {q: (fix(r[0]), fix(r[1])) for q, r in out.items()}
    return out, ren.get(start, start), list(zip(zero_only, one_only))


def apply_merges(M, start, pairs):
    ren = {}
    out = dict(M)
    for a, b in pairs:
        out[a] = (M[a][0], M[b][1])
        ren[b] = a
        del out[b]
    fix = lambda t: (t[0], t[1], ren.get(t[2], t[2]))
    return {q: (fix(r[0]), fix(r[1])) for q, r in out.items()}, ren.get(start, start)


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


def run(M, start, steps, tape=None, pos=0, watch=None):
    tape = dict(tape or {}); q = start; n = 0
    while n < steps:
        if watch: watch(n, q, tape, pos)
        w, d, nq = M[q][tape.get(pos, 0)]
        tape[pos] = w; pos += 1 if d == "R" else -1; n += 1
        if nq is None: return ("halt", n, tape, pos)
        q = nq
    return ("running", n, tape, pos)


# ---------------------------------------------------------------- seeded checks

def parse_tape(s):
    return {i: 1 for i, c in enumerate(s.replace(" ", "")) if c == "1"}


def block_at(tape, pos):
    lo = hi = pos
    while tape.get(lo - 1, 0): lo -= 1
    while tape.get(hi + 1, 0): hi += 1
    return hi - lo + 1


def tested_blocks(M, start, steps, tape=None, pos=0, entries=(("g0", 1),)):
    """Blocks whose primality test starts within `steps` steps (entries: (state, symbol) that begin a test)."""
    out = []
    def watch(n, q, t, p):
        if (q, t.get(p, 0)) in entries:
            out.append(block_at(t, p))
    r = run(M, start, steps, tape, pos, watch)
    return out, r


def reference():
    import importlib.util
    spec = importlib.util.spec_from_file_location("_lemoine_reference", ROOT / "problems/lemoine/reference.py")
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    return mod


def expected_tests(ref, n_max, n0=7):
    out = []
    for n in range(n0, n_max + 1, 2):
        out += list(ref.tests(n))
    return out


def seeded_run(M, seed, steps, target_steps=None):
    """(used rows, target configurations) from `steps` steps of the seeded run (copied from tools/boot_search.py)."""
    tape = parse_tape(seed["tape"]); q = seed["state"]; pos = seed["head"]
    used, targets = set(), {}
    for n in range(steps):
        s = tape.get(pos, 0)
        if target_steps is None or n < target_steps:
            cells = frozenset(p - pos for p, v in tape.items() if v)
            targets.setdefault(q, set()).add(cells)
        used.add((q, s))
        w, d, nq = M[q][s]
        tape[pos] = w; pos += 1 if d == "R" else -1
        if nq is None:
            raise RuntimeError("seeded run halted")
        q = nq
    return used, targets


def free_rows(M, used, needed):
    live = set(used) | set(needed)
    return [(q, s) for q in M for s in (0, 1) if (q, s) not in live]


# ---------------------------------------------------------------- boot search (DFS over the free rows, as tools/boot_search.py)

def search(M, free, targets, max_steps=40, max_assign=2, starts=None, limit=20):
    """DFS over assignments of the free rows from the blank tape; yields (start, assignment, steps), up to `limit` per start."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * max_steps + 1000))
    states = list(M)
    options = [(w, d, nq) for w in (0, 1) for d in ("L", "R") for nq in states]
    free = set(free)
    found = []

    def matches(q, tape, pos):
        if q not in targets:
            return False
        return frozenset(p - pos for p, v in tape.items() if v) in targets[q]

    def rec(q, tape, pos, assign, n):
        if n and matches(q, tape, pos):
            found.append((dict(assign), n)); return len(found) >= limit
        if n >= max_steps:
            return False
        s = tape.get(pos, 0)
        if (q, s) in free and (q, s) not in assign:
            if len(assign) >= max_assign:
                return False
            for opt in options:
                assign[(q, s)] = opt
                done = step(q, s, tape, pos, assign, n)
                del assign[(q, s)]
                if done:
                    return True
            return False
        return step(q, s, tape, pos, assign, n)

    def step(q, s, tape, pos, assign, n):
        w, d, nq = assign.get((q, s), M[q][s])
        if nq is None:
            return False
        old = tape.get(pos, 0)
        tape[pos] = w
        ok = rec(nq, tape, pos + (1 if d == "R" else -1), assign, n + 1)
        tape[pos] = old
        return ok

    for start in (starts or states):
        found.clear()
        rec(start, {}, 0, {}, 0)
        for assign, n in found:
            yield start, assign, n


def with_boot(M, assign):
    out = dict(M)
    for (q, s), opt in assign.items():
        row = list(out[q]); row[s] = opt; out[q] = tuple(row)
    return out


# ---------------------------------------------------------------- variants

SEED = dict(state="g0", tape="111 0 11", head=0, needed=[("F3", 0), ("g1", 0)])   # n = 7, q = 2. g1 on 0 (a block of length 1 is composite) is only reached at p = 1, i.e. on the halt path
SEED_Q1 = dict(SEED, tape="11111 0 1")                                              # n = 7, q = 1: tests 5 and 1 first (the 31-state machine's seed)

VARIANTS = {
    # name: (keep_pr, fill_first, q1, merge pairs (zero_only, one_only))
    "29a": (False, False, False, [("Z1", "CR")]),
    "29b": (False, False, False, [("U3a", "CR")]),
    "30": (False, False, False, []),
    "30pa": (True, False, False, [("Z1", "CR")]),
    "30pb": (True, False, False, [("U3a", "CR")]),
    "29c": (False, True, False, [("Z1", "V")]),
    "29d": (False, True, False, [("Z1", "CR")]),
    "30f": (False, True, False, []),
    # g9 on 1 is never read inside the test, so g9 is a zero-only state too: no free rows remain for a boot
    "28a": (False, True, False, [("Z1", "CR"), ("g9", "V")]),
    "28b": (False, True, False, [("Z1", "V"), ("g9", "CR")]),
    # q := 1 per new n (tests reference.tests(n, 1)): 29 as designed
    "29q": (False, True, True, []),
    "28qa": (False, True, True, [("Z1", "CR")]),
    "28qb": (False, True, True, [("g9", "CR")]),
}


def build(variant, boot=None):
    keep_pr, fill_first, q1, pairs = VARIANTS[variant]
    M = lemoine_next(keep_pr=keep_pr, fill_first=fill_first, q1=q1)
    M, start = apply_merges(M, "g0", pairs)
    if boot:
        M = with_boot(M, boot)
    return M, start


def check_design(M, ref, n_max=151, steps=60_000_000):
    """The seeded run from n = 7, q = 2 tests exactly reference.tests(n) for n = 7, 9, ... through n_max."""
    exp = expected_tests(ref, n_max)
    got, r = tested_blocks(M, "g0", steps, parse_tape("111 0 11"), 0)
    assert r[0] == "running", r[:2]
    assert len(got) >= len(exp), (len(got), len(exp), "raise steps")
    assert got[: len(exp)] == exp, (got[:60], exp[:60])
    # seeded n = 3 and n = 5 halt; seeded n with a pair runs to the reference representation from that q on
    for p, q, halts in [(1, 1, True), (3, 1, True), (5, 1, False), (11, 4, False), (9, 3, False)]:
        assert seeded_pair(M, p, q, ref) == halts, (p, q)
    return len(got), got[-1]


def seeded_pair(M, p, q, ref):
    """True if the seeded search for n = p + 2q from q on halts; else asserts the tape is the reference representation and returns False."""
    n = p + 2 * q
    tape = parse_tape("1" * p + "0" + "1" * q); pos = 0; st = "g0"; steps = 0
    while True:
        s = tape.get(pos, 0)
        if st == "g0" and s == 0 and steps:
            break
        w, d, nq = M[st][s]
        tape[pos] = w; pos += 1 if d == "R" else -1; steps += 1
        if nq is None:
            return True
        st = nq
        assert steps < 3_000_000
    rep = next((n - 2 * r, r) for r in range(q, n) if ref.is_prime(n - 2 * r) and ref.is_prime(r))
    blocks = []
    for c in sorted(c for c in tape if tape[c]):
        if blocks and c == blocks[-1][1] + 1:
            blocks[-1][1] = c
        else:
            blocks.append([c, c])
    assert [hi - lo + 1 for lo, hi in blocks] == list(rep), (blocks, rep)
    return False


def boot_search(variant, max_steps_list=(60, 150, 300), max_assign_list=(1, 2, 3), seed=SEED, seed_steps=300_000, target_steps=30_000, verbose=True, limit=20):
    M, start = build(variant)
    used, targets = seeded_run(M, dict(seed, state=start), seed_steps, target_steps)
    free = free_rows(M, used, seed["needed"])
    if verbose:
        print(f"[{variant}] {len(M)} states; free rows: {free}")
    for max_steps in max_steps_list:
        for max_assign in max_assign_list:
            if max_assign > len(free):
                continue
            t0 = time.time()
            hits = list(search(M, free, targets, max_steps=max_steps, max_assign=max_assign, limit=limit))
            if verbose:
                print(f"[{variant}]   max_steps={max_steps} max_assign={max_assign}: {len(hits)} hits ({time.time() - t0:.0f}s)")
            if hits:
                return M, start, hits, free
    return M, start, [], free


# the result: variant 29d with the boot found by boot_search (start U2, 34 steps from the blank tape to a configuration of the seeded run)
FINAL = dict(variant="29d", start="U2", boot={("V", 0): (1, "L", "g7"), ("g9", 1): (1, "L", "U2")}, boot_steps=34)


def final():
    """The 29-state machine with its boot: (M, start)."""
    M, _ = build(FINAL["variant"], boot=FINAL["boot"])
    return M, FINAL["start"]


def test_entries(M):
    """(state, symbol) pairs that begin a primality test: g0 on 1, and PR on 1 when the design keeps PR."""
    return {("g0", 1)} | ({("PR", 1)} if "PR" in M else set())


def clean_boot(M, start, assign, exp):
    """A boot is clean if the blank-tape run's tested blocks are exactly the reference sequence (no spurious test during the boot)."""
    B = with_boot(M, assign)
    got, r = tested_blocks(B, start, 2_000_000, entries=test_entries(B))
    return r[0] == "running" and got[: len(exp)] == exp[: len(got)] and len(got) > 20, got[:12]


def main(argv):
    ref = reference()
    if "--search" in argv:
        M = lemoine_next()
        print("design:", len(M), "states")
        n_tests, last = check_design(M, ref, n_max=101, steps=12_000_000)
        print(f"seeded design OK: {n_tests} tests, last block {last}; halts for n = 3, 5; pairs for n = 7, 15, 19")
        exp = expected_tests(ref, 400)
        for variant in argv[argv.index("--search") + 1:] or ("28a", "28b", "29c", "29d", "30"):
            Mv, start, hits, free = boot_search(variant, max_assign_list=(0, 1, 2, 3))
            for st, assign, n in hits:
                ok, prefix = clean_boot(Mv, st, assign, exp)
                print(f"[{variant}] boot: start {st}, {n} steps, rows {assign}  clean={ok} {prefix}")
        return 0
    M, start = final()
    out = ROOT / f"problems/lemoine/machines/lemoine_next{len(M)}.tm"
    if "--emit" in argv:
        print("emit", out, emit(M, start, out))
    # evidence: blank-tape tested blocks against the reference order, seeded answers, a long run
    steps = int(argv[argv.index("--steps") + 1]) if "--steps" in argv else 60_000_000
    got, r = tested_blocks(M, start, steps, entries=test_entries(M))
    exp = expected_tests(ref, 1001)
    n_done = 7
    k = 0
    while k + len(list(ref.tests(n_done))) <= len(got):
        k += len(list(ref.tests(n_done))); n_done += 2
    print(f"blank tape, {r[1]:,} steps ({r[0]}): {len(got)} tests, match={got == exp[:len(got)]}, complete through n = {n_done - 2}, last block {got[-1]}")
    for p, q, halts in [(1, 1, True), (3, 1, True), (5, 1, False), (11, 4, False), (9, 3, False), (3, 2, False)]:
        assert seeded_pair(M, p, q, ref) == halts, (p, q)
    print("seeded: n = 3, 5 halt; n = 7, 15, 19 run to the reference representation")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
