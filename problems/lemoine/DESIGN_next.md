# Lemoine below 31: a 29-state candidate

**Status: candidate, finite evidence only.** `machines/lemoine_next29.tm` (generator `tools/hand_next.py`, tests `tests/test_lemoine_next.py`) is a two-symbol blank-tape machine for Lemoine's conjecture with 29 states, two fewer than the Lean-verified `machines/lemoine_hand31.tm`. It has no Lean proof and is not registered in `problem.yaml`; the 31-state machine and its files are untouched.

## Design

Same tape and same pair order as the 31-state machine: `1^p 0 1^q` with p + 2q = n; for each odd n from 7, q = 2, 3, … with p = n − 2q, p tested first, then q. The 18-state primality gadget (states 0..15, 18, 19 of Leng's 25-state Goldbach machine, named `g0..g19`) and the composite path (`comp CL CR CR2 F2 F3`: fill the block's left neighbour, read one further to tell p-tested from q-tested, move the separator left, erase p's first cell, HALT if p was 1) are those of the 31-state machine. Two changes:

1. **No `PR`.** The gadget's prime exit (`g2`, `g3` on 0) steps right into `g0` itself. On 1 that is q's first cell and `g0`'s own move `1 R g1` starts q's test; on 0 that is the blank beyond q, so both were prime, and `g0` on 0 — the gadget row the test never reads, which the 31-state boot used — starts NEXT.
2. **NEXT is "unfail", not a double copy.** The composite action is (p, q) → (p − 2, q + 1). Its inverse (p, q) → (p + 2, q − 1) keeps n and, iterated until q is exhausted, leaves the single block `1^n`; adding two cells then gives n + 2 with q = 2. Each unfail step: fill the separator, erase q's first cell (the new separator), walk left over p and append one cell, walk right to the separator. Exhaustion is seen by `U2` reading 0 where q's next cell should be: the tape is then `1^(n+1)` (the last separator was filled ahead of time); `U2` writes one more cell, `V` steps back over it into `CL`, which erases p's last cell, and `F2`/`F3` erase p's first cell as in every composite step: `1^(n-2) 0 11`. The walk from the exit position (two cells right of q) back to q's first cell costs `Z1` (over the blank) and `Z2` (over q, filling the separator on arrival).

| group | states | count |
|---|---|---|
| gadget | `g0..g15 g18 g19` | 18 |
| composite path | `comp CL CR CR2 F2 F3` | 6 |
| NEXT | `Z1 Z2 U1 U2 V U3` | 6 |
| designed | | 30 |
| half-merge `Z1` (read only on 0) with `CR` (read only on 1) | | **29** |

The 31-state machine's NEXT (`X1..X7`, a travelling-hole double copy of q onto p's left end followed by q := 2 through the composite action) is replaced by the 6-state walk-back-and-unfail, and `PR` is absorbed by `g0`: 32 → 30 designed. Both designs have exactly one useful half-merge.

Row-by-row (final table, start `U2`):

```
g0 = 0 L Z1  1 R g1      both prime -> NEXT | test the block under the head
Z1 = 0 L Z2  0 R CR2     (merged CR) over the blank right of q | CR: undo comp's fill, walk right
Z2 = 1 R U2  1 L Z2      left over q; at the separator fill it and step onto q's first cell
U2 = 1 L V   0 L U3      q exhausted: one more cell, V steps back into CL | erase q's first cell
U3 = 1 R U1  1 L U3      left over p; append one
U1 = 1 R U2  1 R U1      right over p; fill the separator, onto q's next cell
V  = 1 L g7  1 L CL      (on 0: boot row) | step back over the extra cell into CL
g9 = 0 R g10 1 L U2      (on 1: boot row)
```

## Boot

Free rows after the merge: `g9` on 1 (never read inside the test) and `V` on 0 (V is only ever entered on 1). `tools/hand_next.py` runs the DFS of `tools/boot_search.py` (copied, with a hit limit and adjustable step bound) over these rows and every start state, against the configurations of the run seeded with `111 0 11` in `g0` (n = 7, q = 2). Shortest clean boot: start `U2`, `V/0 = 1 L g7`, `g9/1 = 1 L U2`, 34 steps from the blank tape to a configuration of the seeded run, with no primality test entered before the join (the blank-tape tested-block sequence starts 3, 2, 5, 2, …). Other boots exist (38–45 steps, start `U2` or `V`); none shorter than 34 with ≤ 2 rows.

## Evidence (all finite)

- `python tools/hand_next.py --emit` — blank tape, 6·10⁷ steps in Python: 318 primality tests, exactly the concatenation of `reference.tests(n)` for n = 7, 9, …, complete through **n = 163** (last block 157). Seeded `1 0 1` (n = 3) and `111 0 1` (n = 5) halt; seeded n = 7, 15, 19 from a chosen q run to the reference representation and then NEXT.
- Native run (`bb.native`, `tools/tmrun`): **2·10⁹ blank-tape steps, no halt** (5 s).
- `tests/test_lemoine_next.py` (11 tests, ~2 s): exact table shape (29 states, start `U2`, the only halt `F3` on 0); gadget rows equal `lemoine_hand31.tm`'s except the two exits and the two free rows, composite rows equal with `CR` renamed; the generator reproduces the artifact; the 34-step boot joins the seeded run and the runs coincide for 20 000 steps; 6·10⁶-step blank walk equals the reference order (157 tests, last block 89); seeded answers; NEXT from a prime pair yields `1^(p+2q-2) 0 11`.
- `bb.minimize.minimize_nql` finds no equivalent states in the 29-table.

## What was tried below 29

Designed variants and boot searches (all with the seed n = 7, q = 2, targets = the first 30 000–200 000 configurations of the seeded run; `max_assign` = number of free rows assigned; step bound = boot length):

| variant | states | free rows | search | result |
|---|---|---|---|---|
| `29a`/`29b`: first NEXT (separate `U3a` fill state, exhaustion via `comp`), `Z1`+`CR` or `U3a`+`CR` merged | 29 | `g9/1` + one | ≤ 300 steps, ≤ 2 rows | no boot |
| `30`, `30f` (unmerged), `30pa`, `30pb` (`PR` kept, `g0/0` free) | 30 | 3–4 | ≤ 150 steps, ≤ 2 rows | clean boots at 32–56 steps |
| `29c`/`29d`: fill-first NEXT (this design), `Z1`+`V` or `Z1`+`CR` merged | 29 | 2 | ≤ 60 steps, ≤ 2 rows | **clean boots, 34 steps (29d), 38 steps (29c)** |
| `28a`/`28b`: both half-merges (`g9` is also read only on 0) | 28 | none | deterministic run from all 28 starts, 20 000 steps each, against 100 000 seeded configurations | no join |
| `29q`: q := 1 per new n (exhaustion handed to `comp`'s p-tested path, no `V`; tests = `reference.tests(n, 1)`) | 29 | 3 | ≤ 150 steps, ≤ 3 rows | boots at 119–124 steps (no gain over 29d) |
| `28qa`/`28qb`: `29q` merged | 28 | 1 | ≤ 1000 steps, 1 row; deterministic 300 000 steps from all starts | no boot; the runs halt or reach only pairs with even n such as (2, 2), (4, 1), never the seeded run |

Structural ideas that did not pan out: reversing the pair order (p = 3 upward) makes both actions cost more; a mirrored layout `1^q 0 1^p` makes the composite path cost 6+ states; marking the block under test with the separator removes the distinction the composite exit needs; erasing q from its right end (which would make the walk-back free) either merges p and q when the separator is filled or cannot detect exhaustion without an extra state; reusing `comp`, `U1`, `U3`, `F2` for `Z2`/`CR2` breaks the invariant in each case. A 28 would need either a boot that the exhaustive scans above rule out for these tables, or a design that removes one of `Z1 Z2 U1 U2 V U3` or `CR CR2` structurally.

## Gaps

- **No Lean proof.** The 31-state machine's `Lemoine31` development (gadget pointer/trial-division lemmas, both composite continuations, the copy by induction on q, the per-n search) would need a new NEXT lemma (the unfail loop by induction on q, its exhaustion step) and the `g0`-as-`PR` exit statement; the composite path and the halts carry over.
- Not registered in `problem.yaml` / `README.md` / `LADDER.md` (frozen for this task); `bb.check lemoine` still checks only the 31.
- Evidence is finite: reference order through n = 163 on the blank tape, 2·10⁹ steps without a halt.
