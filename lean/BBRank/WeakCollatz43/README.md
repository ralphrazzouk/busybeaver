# Verified 43-state weak Collatz machine

## Exact endpoint

`Halts.lean` proves `BBRank.WeakCollatz43.halts_iff_not_weakCollatz` with no additional hypotheses:

```lean
Multi.Halts BBRank.WeakCollatz43.M43.machine (by decide : 0 < 43) ↔
  ¬ BBRank.WeakCollatz.WeakCollatz
```

This is the actual unchanged generated `Machine43.lean`, not a refinement assumed equivalent to the older 51-state machine. A read-only comparison with `problems/weak_collatz/machines/weak_collatz_hand43.tm` verified all 86 half-rows and all 43 state names. The textual table's SHA-256 is `597fd27e0378f65630fc2b90dd92b3702bc23c77c155857c7fd3ad5165e6c519`.

## Representation and contracts

`cfg q L R` is an actual `Multi.Cfg 43 2`: L is nearest-first and R includes the head. `Reach` is `Multi.ReachesM M43.machine`, so all macro composition uses actual machine transitions. No abstract-machine equivalence or sampled merge is assumed.

`runCfg c u n v` is O5 on V's marker one. The natural parameter `u` is the occupied capacity suffix length; capacity is `k = c + u + 1`. Thus every valid contract parameterization `0 ≤ c < k` is represented by `u = k - c - 1`. From left to right, its nonblank-supported layout is:

```text
1 0^(c+1) 1^u 0 1^(n+1) 0 1^(v+1)
```

The exact 213-transition OB blank boot reaches `runCfg 2 0 3 3`, hence `n = v = k = 3` and `c = 2`. This finite certificate includes the preliminary round 2 and its ignored equality guard; it does not treat the first O5 encounter as the round-3 boundary.

For every positive input value, `value_step` computes T and reaches CI1 on the actual N/V separator, preserving an arbitrary left context. COUNT follows via CI1/CI3/D4. A positive budget consumes one zero before comparison. Unequal comparison restores N and V and returns to O5 with `(c, u)` changed to `(c - 1, u + 1)`. Equality reaches the actual undefined Q6x/0 transition. At zero budget, T is still evaluated, but its result is not compared: the sentinel moves left once, capacity grows once, N increments, V is erased, and N is copied only into V.

The changed routes are proved directly against the table:

- `even_frame`: six explicit transitions through E1/O7/O2/O9/V3b/CI1 implement `1000 → 1100`, with arbitrary unread frames. Pair erasure supplies the required three trailing blanks.
- `compare_enter`: CI5/0 enters Q7 directly on V's marker one.
- `restore_frame`: five explicit transitions through D4/CT/CS/D7 restore a hole with two known ones immediately to its left. `compare_lt_finish` requires positive matched length; `compare_ne` derives this from positive V. The invalid zero-value restoration case is not asserted.
- `next_copy`: the unbounded NF/NG/NI/NJ/NK travelling-hole loop copies N only into V, preserving its arbitrary capacity frame.
- CI4/0 is certified as part of the full table and finite boot, but symbolic comparison enters CI4 on one. CS/1 is explicitly used by the positive-value less-than return; reset uses CS/0.

## Schedule and completeness

Fresh round n is `runCfg (n - 1) 0 n n`. `iteration_prefix` proves that j nonhalting comparisons reach `runCfg (n - 1 - j) j n (T^[j] n)`. `round_advance` assumes no return only for `1 ≤ j ≤ n - 1`; it then composes the additional unconditional guard evaluation and reset. There is no no-equality assumption on `T^[n] n`. Thus a nonhalting round evaluates T n times and compares n - 1 times.

`round_outcome` proves finite progression or an earlier halt for every budget and positive value. `round_access` reaches every later fresh n unless the machine already halted. `hit_within` covers the last available comparison, but never treats the guard as a comparison. Soundness uses strong induction on a proposed finite machine halting time and positive-time macros, not termination of arbitrary Collatz orbits.

`Cycle.lean` proves the stronger completeness bound in this namespace. `T_cycle_avoids_one_two` shows every iterate of a cycle through n ≥ 3 is at least 3. `T_cycle_large_strong` constructs the maximum m of the finite minimal-period orbit, proves its p points are distinct using Mathlib's `iterate_injOn_Iio_minimalPeriod`, and bounds its cardinality by `Icc 3 m`. Consequently `1 ≤ p ≤ m - 2`, which fits round m's m - 1 comparisons. `short_counterexample_of_not_weak` uses the existing arithmetic C/T cycle bridge from `WeakCollatz/Program.lean`, discards its insufficient old numerical bound, and derives the new bound independently. No theorem about the old machine's halting behavior is imported.

## Validation and axioms

These commands passed from `BusyBeaver/lean` using the pinned Lean `4.14.0-rc2` toolchain:

```sh
lake build BBRank.WeakCollatz43.Halts BBRank.WeakCollatz43.Audit
lake env lean BBRank/WeakCollatz43/Audit.lean
```

The final equivalence's transitive axioms are exactly `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. The latter is used only for exhaustive finite table certificates and the finite boot certificate; all unbounded macros and simulation arguments use symbolic proofs. Both `T_cycle_large_strong` and `short_counterexample_of_not_weak` have only `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted proofs or custom axioms. `Audit.lean` prints the public signatures and transitive axiom lists.

The build reports pre-existing linter warnings in `Core/Tape.lean`, `Core/Framework.lean`, and `WeakCollatz/Program.lean`; none are proof gaps. The previously reported 41,539 actual-table tests and blank run through n = 40 were not rerun for this proof task and are not proof assumptions.

## Gaps and integration boundary

There are no remaining proof obligations for the stated halting equivalence. The proof does not decide weak Collatz or unconditionally decide whether this machine halts. Lean models Q6x/0 as an undefined transition, whereas the textual interpreter performs its terminal write/move before stopping; this conventional final-head difference does not affect the halting proposition.

All authored source and report files are under `lean/BBRank/WeakCollatz43/`. The generated machine, older proofs, root imports, `Verified`, builders, scratch contracts, and metadata were not edited. Repository-wide integration and metadata updates remain for the main agent after its independent build.
