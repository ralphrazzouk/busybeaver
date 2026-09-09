# Hand-built Markov machine: design notes

Goal: a 2-symbol Turing machine with as few states as possible, ideally 20–35, that halts from the blank tape iff the Markov uniqueness conjecture is false, together with a Lean proof of that equivalence (spec: `lean/BBLadder/Markov/Main.lean`, `halts_iff_counterexample`).

The NQL-compiled machine (349 states) pays for a general register machine: a binary program counter, a dispatcher, and register copying that accounts for a quarter of the states. None of that is needed. The Goldbach 25-state machine is the model: registers are unary blocks separated by single zeros, the "program" is the state graph itself, and each arithmetic primitive is a small loop of 2–5 states.

## 1. Reformulation

### 1a. The key fact: no equality test is needed (verified, `g_algorithm.py`)

Fix z ≥ 2 and x, and let f(y) = 3xz·y − (x² + y² + z²) = R − L. Then f(y+1) − f(y) = 3xz − (2y+1) ≥ z − 1 > 0 for y ≤ z, so f is strictly increasing on 1..z and has at most one zero there. Consequently the y-scan does not need to compare two blocks L and R for equality at each step. Put A = x² + z² + 1 and B = 3xz (the values of L and R at y = 1). If B > A, no y works for this x. Otherwise set G = A − B ≥ 0 and repeatedly subtract B − 3, B − 5, B − 7, ...; a hit is exactly "G = 0 before a subtraction would go negative". A and B themselves are maintained across x by A += 2x+1, B += 3z, and across z by A += 2z+1, B += 3 (at x = 1).

So the entire search is built from three primitives: **increment**, **add block P to block Q**, and **decrement with zero test** ("subtract block P from G, stopping if G hits 0 or would go negative"). No multiplication and no block-equality test. `g_algorithm.py` checks this against brute force for z ≤ 1200, and also checks the two side facts: for z ≥ 3 no solution has x = y (so ordered count = 2 × unordered, and the halting condition is *third ordered hit*), and z = 1, the only case where a step B − (2y+1) is 0, is harmless because its hit is found before any step.

The cost moves to the *add* primitive, which must copy a block without destroying it. With two symbols that is the single hard problem of the design, discussed in §2.

### 1b. Discarded alternatives

For a fixed z, the pairs (x, y) with 1 ≤ x ≤ y ≤ z and x² + y² + z² = 3xyz are what we count. Reformulate to kill the multiplications.

**Quadratic in y**: Fix x, z. Then f(y) = y² − 3xz·y + (x² + z²) and we want f(y) = 0. As y increases by 1, f changes by Δ(y) = 2y + 1 − 3xz. So one can scan y with two unary counters, f (which may be negative, handled below) and Δ, using only additions. The compiled variants `incr_unordered` / `ordered` in `variants.py` do exactly this and lose to the naive version *under the compiler*, because each extra register costs a transfer routine there. By hand the tradeoff flips: an addition of one unary block to another is ~3 states, a multiplication is a nested loop of ~8.

**Vieta instead of scanning**: Given a Markov triple (x, y, z), the other root of the quadratic in y is y' = 3xz − y. So for fixed (x, z) there are at most two y, and if one is known the other is free. We only need to *detect* whether a second pair (x', y') ≠ (x, y) with maximum z exists, so a simpler counting suffices: count all solutions (x, y) of x² + y² + z² = 3xyz with 1 ≤ x, y ≤ z (ordered). For z ≥ 3 no solution has x = y (2x² + z² = 3x²z ⇒ z ∣ 2x² and z ≥ 3x²/… ⇒ only (1,1,1), (1,1,2)). Hence for z ≥ 3 the ordered count is exactly twice the unordered count, and uniqueness fails at z iff the ordered count ≥ 3, iff ≥ 4. Counting ordered pairs removes the `y ≥ x` constraint, so the inner loop is a clean rectangle 1..z × 1..z.

**Avoid negatives**: Keep two non-negative registers L = x² + y² + z² and R = 3xyz and compare for equality by simultaneous decrement (destructive) or by marking (non-destructive). Or keep D = R − L clamped at 0 plus a flag; equality is D = 0 with the flag clear. Which is cheaper depends on the tape layout.

**Alternative: enumerate the Markov tree**: Vieta jumping from (1,1,1) generates every Markov triple exactly once as a binary tree. Uniqueness fails iff two distinct tree nodes have the same maximum. Detecting that on a tape requires storing all maxima seen so far (unbounded list) and comparing, expensive in states. The brute-force z-scan is the right shape for a TM even though it is exponentially slower; state count, not time, is what we minimise.

## 2. Tape layout

The primitives from §1a and what each costs on a 2-symbol tape:

- **Zero test / decrement of G**: If G is stored as a block that is only ever decremented (within the y-loop) and rebuilt (per x), it can be consumed destructively from one end: ~2 states, and the zero test is "the block is gone" (detected because the neighbouring separator is reached). Use unary+1 or a double-zero left boundary so that "gone" is distinguishable from "separator".
- **Subtract block P from G**: For each cell of P, remove one cell of G. Non-destructive iteration over P with two symbols is impossible in place, but P may be **translated** instead: erase P's leftmost 1 and write a 1 at its right end, so P shifts right by one cell per unit and is intact (though displaced) after a full pass. This is free if P is the *rightmost* register (unbounded room on the right) and the register to its left is found by walking left over the gap of zeros. Cost ~5 states including the trip to G and back. The growing gap is harmless if P is always located by "walk right until a 1".
- **Add block P to Q**: Same translation trick for P; Q grows at its right end, so Q must be adjacent to free space too, either Q is also at the tape's right edge (then P and Q cannot both be), or Q's growth pushes a *movable* block. Design choice: keep the registers that grow (A, B, G) at the right, in the order `... | z | x | y | A | B | G`, with y implemented as a countdown and dy = 2y+1 folded into the subtraction (subtract B, then add back 2y+1: adding 2y+1 to G is "add y twice and one more", again by translating y).
- **Loop control** (y from 1..z, x from 1..z, z → z+1) is `dec-with-zero-test` on countdown copies of z, which again means copying z (translate) once per x and once per z.

Estimated budget: translate-and-act loop 5 states, used in four roles (subtract B from G, add y to G twice, add x/z to A and B, copy z to countdown), if the state graph can share the loop body by entering with different "return" behavior this is ~5 + 4·2, otherwise ~4·5 = 20; zero tests and loop control ~6; hit counting (third hit halts) 2; halt 1. **Realistic range**: 30–40 states; 25 needs sharing. Proposal A below is the pre-1a layout kept for reference.

### Proposal A (superseded by §1a; kept for reference)

```
... 0 0 | 1^z | 0 | 1^x | 0 | 1^y | 0 | 1^L | 0 | 1^R | 0 | flag | 0 0 ...
```

Registers in unary, separated by single zeros, all to the right of the head's home position. `flag` is one cell: 1 if a solution has already been found for this z. Head returns to the leftmost block between phases.

Phases per (x, y):

1. **Build L = x² + y² + z²**: Rather than squaring from scratch, maintain L incrementally: L(x, y+1) = L(x, y) + 2y + 1, L(x+1, 1) = L(x, 1) + 2x + 1 − (y-part reset). Incremental maintenance needs "copy block y to L twice and add one", which is a copy loop (~4 states) run twice.
2. **Build R = 3xyz**: Also incremental: R(x, y+1) = R(x, y) + 3xz. Keep the block 3xz as a separate register K; K(x+1) = K(x) + 3z. So R needs an add-K loop, K needs an add-3z loop, both are copy loops.
3. **Compare L = R**: Walk both blocks in lockstep marking cells (write 0, then restore), ~4 states, or destructively decrement both to zero (then L and R must be rebuilt, which incremental maintenance forbids). Use marking with an alternate symbol trick: we only have two symbols, so marking means temporarily zeroing and restoring by a return sweep.
4. **On equality**: if flag set, **halt**; else set flag.
5. **Advance y**; at y > z reset y, advance x; at x > z reset x, clear flag, advance z.

Rough state budget: copy-with-restore loop 4, three additions sharing one copy loop by entering at different positions ≈ 8, comparison 4, loop control for y/x/z ≈ 6, flag handling 2, halt 1. Around 25–30 if the copy loop can be shared, otherwise 35–40.

## 3. Tape layout (proposal B: fewer registers, no restore sweeps)

Make comparison destructive and cheap by not keeping L and R at all. Instead scan y with the *difference* representation: at fixed (x, z), initialize D = x² + z² − 3xz·1 + 1 (the value of f at y = 1, may be negative), this is the problem. Alternative: since f(y) = (y − a)(y − b) with a + b = 3xz and ab = x² + z², and both roots are positive integers when solutions exist, use the second-root trick: a solution y means y ∣ x² + z² and (x² + z²)/y = 3xz − y. Divisibility tests are expensive. Proposal A is simpler; keep B as a fallback if A's restore sweeps blow the budget.

## 4. Search strategy for the state count

Once a correct hand-built machine exists at ~35 states:

1. Dump its execution trace on the blank tape for 10⁷ steps and check which (state, symbol) transitions are *never taken*, each is a free transition that can be merged (this is exactly how Goldbach went 26 → 25, see `resources/goldbach_tm/26_to_25.md`).
2. Search for pairs of states with identical rows, or rows identical up to a state renaming that is consistent (automaton minimization on the reachable part).
3. Try to make the halting transition coincide with an existing unused transition rather than a dedicated state.
4. Verify every candidate with `problems/markov/check.py`-style tests (rigged halting conditions) before touching the Lean proof.

## 5. Lean proof plan

Follow `resources/goldbach_tm/GoldbachTm/Tm25/Content.lean`:

- `Basic.lean` already defines the machine model, `nth_cfg`, `Halts`, `MarkovTriple`, `markovPairs`, `CounterexampleAt`, and proves `markovUniqueness_iff`.
- For the hand-built machine, define the invariant configuration `cfgTop z` (head at home, tape = registers for (z, x = 1, y = 1, L, R, flag = 0)).
- Lemma `leap`: from `cfgTop z` with `(markovPairs z).card ≤ 1`, the machine reaches `cfgTop (z + 1)` in finitely many steps, never hitting `none`. Proved by an inner induction over (x, y) with a sub-invariant `cfgInner z x y found`, using a tactic like Goldbach's `forward` to step the machine symbolically.
- Lemma `leap_halt`: from `cfgTop z` with `2 ≤ (markovPairs z).card`, the machine halts.
- `never_halt`: if `∀ z, ¬ CounterexampleAt z`, induction gives `∀ i, nth_cfg i ≠ none`.
- `halt`: if `CounterexampleAt z₀` for the least `z₀`, chain `leap` up to `z₀` then `leap_halt`.

Both directions together are `halts_iff_counterexample`, and `halts_iff_not_uniqueness` already follows in `Main.lean`.

The proof for the compiled 349-state machine is not planned; the point of the hand-built machine is to be small enough that the tape invariant can be written down.

## 6. Status: a 73-state, 11-symbol machine exists (`handbuilt.py`)

The first hand-built machine is **multi-symbol**: one contiguous block of non-blank cells, each cell's symbol naming the register it belongs to (`Z V W O D B G H`), plus `X` for dead cells and `M` as the mark used during non-destructive copies. A register's value is the number of its cells; cell *order* is irrelevant to the semantics, except for one fact the subtract loops rely on: cells appended later sit further right, so "scan right from the marked cell" finds them. The program is `program.py` (registers z, D0, D, B, V = 2x+1, W = 2y+1, G, H; halt on the third ordered hit at one z; start at z = 2 because at z = 1 the x-loop would never end).

`handbuilt.py` is a tiny assembler with six macros, `home`, `append`, `kill`, `copy` (mark / append / unmark), `sub` (mark / kill / unmark, with an underflow exit), `zero_test`, and the machine is the program spelled out with them: **73 states × 11 symbols**, exactly one halting transition (`hit.c2` reading `H`). Verified by running it 2·10⁷ steps (reaches z = 14) and comparing its hit and round events against `program.py` (hits at z = 2, 5, 13 with counts 1, 2, 2; D0 = (z−1)(z−2) at every round), and by rigged thresholds: halt on the first hit fires at z = 2 after 155 steps, on the second at z = 5 after 35,925 steps. Table in `assets/machines/markov_73x11.txt`, graph in `assets/graphs/markov_73x11.png`.

Only 468 of the 803 (state, symbol) pairs are ever reached, and 13 states read a single symbol (the constant-append chains and the `D0 −= 4` chain). That is the minimization room: merging append chains into the copy loops that precede them, sharing `home` states between phases, and folding constants (V = 3, W = 3, D0 −= 4) into neighbouring loops should bring this to ~55. It will not bring it to 30; the register-machine shape costs a `home` per phase.

What this is on the ladder: a placement in the domain **BB(73, 11)**, which nobody tracks. Its value is as the concrete, tested, order-insensitive algorithm that (a) the 2-symbol machine will implement and (b) the Lean proof can follow, the invariant is a vector of eight counts and each macro's effect on it is a one-line lemma. Compiling 11 symbols into 2 naïvely (4 cells per symbol) would multiply states by roughly the decision-tree cost of reading 4 cells (~10×), landing far above 349, so the 2-symbol route must be a genuine redesign with 2–3 registers live at a time, not a compilation.

## 7. The 2-symbol machine: design findings (Sep 2026)

Goal: a 2-symbol machine below 349 states. Findings from a cost model of the straightforward assembly, and two genuine design ideas that change the picture.

**Shrink-only loops (`program2.py`, verified)**: With e = b − w the y-loop is `if g == 0: hit; if g < e: break; g −= e; e −= 2`, and with c = 3z − v the x-loop is `if d < c: round end; d −= c; c −= 2`. Both pairs only shrink. Facts checked against `program.py` to z = 600: e ≥ 1 whenever used, c ≥ 1 while the x-loop runs, g hits 0 only via g = e.

**Boundary shifting makes the y-loop copy-free**: Store the pair as three adjacent runs `NE 0 G 0 E` (E = e+1 cells with a sentinel, G = g+1 cells, NE a single cell). One step: at the NE/G boundary write 1 on the boundary and 0 on G's first cell (NE += 1, G −= 1, no walking), walk right over G and the gap, erase E's leftmost cell unless it is the sentinel, walk back. When E is exhausted NE holds e cells: the pair is now `NE(=e) G(=g−e)` with the new E on the *left*; erase two cells from NE's right end (e −= 2) and run the mirror-image step with roles of left and right swapped. The region's outer footprint is fixed for the whole y-loop, the exhaustion tests are "does the next cell exist", and g < e is "G is down to its sentinel before E is". Estimated 12–16 states for the whole y-loop. The x-loop step (d, c) → (d − c, c − 2) has the same shape and can use the same mechanism.

**Copies are cheap only for a run at a tape end**: Copying a run A into a run B (A preserved) is a hole sweeping through A: `1^a 0 1` → ... → `0 1^(a+1)`, one boundary shift per unit plus a walk to B and back. Cost ≈ 10 + 4r states where r is the number of runs between A and B. When A is at a tape end the rebuilt copy needs no space bookkeeping; in the middle it does, and the walk dominates.

**Cost model of the naive assembly** (run-based macros, layout `Z D0 H C D T E0 | G E`): y-loop 29, x-loop copies and setup 76, x-next 33, hit path 26, round end 42, round start 91, start 13, ≈ 310 states. Copies of D and E0 into the y-loop region (both mid-tape) and the round-start builds (C = 3z − 3, T = 3z from Z; D from D0) are where the states go; navigation is 2 states per run crossed per direction and every macro instance pays its own.

**Second pass (bounce loop worked out, then blocked by space allocation)**: The bounce y-loop can be made concrete: `NE 0 G 0 E`, G = g+1 cells (sentinel), NE initially empty. Per unit of E: walk from the NE/G boundary over G, consume one cell of E, walk back, shift the boundary (`1^ne 0 1^g` → `1^(ne+1) 0 1^(g−1)`, two writes). "g < e" is "G is down to its sentinel while E still has cells", "g = 0" at the loop top is "G has one cell", and after E is exhausted NE holds exactly e cells and becomes the next E with the roles of left and right mirrored; e −= 2 erases two cells at E's outer end. About 13 states per direction, ~38 for the whole y-loop including the hit test. Exhaustion of E is detected from its neighbour: if E sits two blanks away from a register R (double gap) and R is followed by a single-gap run, then "walk over the first run right of G and read the next two cells" distinguishes E (`00`) from R (`01`).

The wall is *space*, not states. G and E must be freshly built every x from D and E0, which are persistent registers with fixed positions; G and E have data-dependent sizes d+1 and e0−3, so the region between D and E0 must hold d+e0 cells, which grows without bound while the region does not. Every layout I tried either (a) needs the middle region to be pre-sized, (b) lets a growing persistent register collide with a neighbour, or (c) leaves the mirrored bounce iterations with no double-gap neighbour to detect exhaustion against. Two-symbol unary machines can only grow a run at a tape end; a computation with several simultaneously growing registers must either shift the tape (NQL's cost) or be restructured so that at most one register per tape end grows. The Goldbach machine gets away with it because its inner loop has one growing quantity.

What would break through: an arrangement of the x-loop in which the y-loop's inputs are consumed and *not rebuilt*, i.e. the next (g, e) is computed from the previous y-loop's leftovers plus a bounded amount of new material. Conservation helps (G's cells are not lost in the bounce, they become NE; E's cells can be trashed into a run at the outer end instead of erased, so d = g_final + trash), but the recovered quantity is spread over two or three runs and merging runs is again a copy. Left as the open design problem; `program2.py` and this section are the specification any future attempt must meet.

**Exact state minimization** (`bb.minimize`, Moore partition refinement on the full transition table) finds no equivalent states in any of the compiled machines (349, 323, 351, 460, 637) nor in the 744-state RH machine: NQL's output is already minimal in that sense. Reductions have to come from the program or the compilation strategy, not from the table.

## 8. 349 → 189 → 156 with Wade's TMBuilder (Sep 2026)

The compiler behind the 432-state ZF machine (`resources/turing_machine_explorer`) is a register
machine like NQL's but with a variable-length instruction pointer (a path in a binary decision
DAG) instead of a fixed-width PC and dispatcher, and cheap per-register overhead (3 states per
register, 1 if `dec` is unused). `markov_tme.py` is `program2.py` in its DSL: **framework 71 +
decision DAG 118 = 189 states**, tested (`--check`): rigged hit budgets halt exactly where the
program predicts (first hit z = 2, second z = 5, never with budget 2 in 2·10⁸ steps), and the
decoded register file agrees with `program2.py` (hits per z, d0 per round) through z = 7.

Why it beats NQL here: NQL charged ~15 states per register in `transfer` routines, so the
8-register shrink-only program compiled to 491; TMBuilder charges 1–3, so the *same* program is
the cheap one. The two compilers reward opposite program shapes.

Three things had to be discovered by experiment to make it work; they are not documented upstream:

1. **Instruction-pointer space**: The IP is as long as the DAG is deep and the default bootstrap
   leaves little room before the register file; a deep right-nested sequence corrupts the
   registers silently. Fix: balanced trees (`pairs`) and the (defined but unused) `large_bootstrap`.
2. **Label placement**: A `label(...)` block must be the car of a pair whose cdr is a *single
   instruction*; otherwise `break_`/`continue_` out of it resume at the wrong node (observed as a
   loop exit acting like `continue` of the enclosing loop). `pairs` enforces this by pairing each
   label block with the next atom or a no-op increment of a dedicated register (costs ~1 state per
   occurrence, 189 rather than the 168 of the broken build).
3. **`add_value` fails for 2** (its recursion collapses to a single string); use explicit `inc`s.

**189 → 156**: In order of payoff: (a) the `nop` pairing was being applied to every subroutine
result (all are tuples), not just to label blocks, marking labels with a `tuple` subclass and
preferring `[atom, label]` pairing removed 15 of 15 no-ops and the `nop` register (−13); (b) drop
the register `t = 3z`: `e0 += 3z` as three increments per unit of `z` (−7); (c) rotate the round
loop so the round-end bookkeeping runs first with the *old* z: `c := 3z_old` is exactly
`3z_new − 3` and `d0 += 2z_old − 2` is `2z_new − 4`, so five correction decrements disappear and
starting at z = 1 yields the z = 2 round for free (−4); (d) the y-loop as `while g ≠ 0` with the hit
block *after* the loop and the underflow branch breaking out of the whole y block, instead of a
zero-test label inside the loop (−2); (e) keep `e0` at `3xz − 2` so `e := e0 − 1` ends in an atom the
y-loop label can pair with (−1 net); (f) no zeroing of `g` before `g := d` and of `d` before
`d := d0`, since both are 0 whenever their loops exit (−2). A label's cdr must be non-empty (an
empty cdr collapses the block and the break depth is computed against the uncollapsed shape) and
`TMBuilder.py` had a typo (`self_sequences`) on the path that re-resolves labels inside
already-added sequences; fixed locally.

A fourth constraint turned up later, in the weak Collatz machine: a failing `decnz` is not a
no-op. In car position a failure skips the cdr, which is the `if` idiom; in the last position
of a block a failure *breaks out of the enclosing loop*. A `decnz` used as a label's atom
neighbour therefore has to be on a register known to be non-zero, or the loop it sits in silently
runs one iteration. The symptom is a machine that is correct on small inputs and wrong on large
ones, so it is worth checking the neighbour of every label.

Remaining structure: 63 framework (20 of it the ten registers at 2 states each, 7 dispatch) and
93 DAG nodes for ~40 program steps. Further candidates: a flag-free subtraction that stops the
copy loop early (tried: +6 nodes for −2 register states, net worse), merging registers (none of
the ten are simultaneously dead), the hit counter as a small state-machine unrolling (likely
neutral). Realistic floor for this compiler ≈ 145–150.

## 9. Numbers to keep in mind

- Compiled with TMBuilder: **156** (§8).
- Compiled with NQL: 419 (first) → 349 (source-level tuning). Compiling `program.py`'s structure (8 registers, no multiplication) gives 491–498 regardless of flag folding: under NQL each register costs more in `transfer` routines than a multiplication loop saves, so 349 is the compiled bound and `program.py` is for hand-building only. The compiler architecture floor is around 300 for any non-trivial program (dispatcher + transfers + init ≈ 60 fixed, plus ~1 state per register-machine instruction).
- Hand-assembled, 11 symbols: 73 states (§6), ~55 after peephole work.
- Hand-assembled, 2 symbols, naive: ≈ 250–310 by the cost model in §8 (not built).
- Goldbach by hand: 25, with primality test. Markov needs no primality test but three multiplications' worth of additions and a two-flag halt condition. 25–35 is the realistic target; below 20 would need a genuinely new encoding.
- Floor: 6 (7 heuristically), same as every open problem.
