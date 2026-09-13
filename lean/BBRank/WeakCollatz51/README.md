# Verified hand-built weak Collatz candidate: 51 states, two symbols

The proof entry point is `Halts.lean`, theorem `BBRank.WeakCollatz51.halts_iff_not_weakCollatz`:

```lean
Multi.Halts M51.machine (by decide : 0 < 51) ↔
  ¬ BBRank.WeakCollatz.WeakCollatz
```

`M51.machine` is the unchanged generated `Machine51.lean` table from `problems/weak_collatz/machines/weak_collatz_hand51.tm`. This is not a refinement of the older 101-state machine. Only the existing arithmetic definitions and cycle lemmas in `WeakCollatz/Program.lean` are reused.

## Representation and schedule

`cfg q L R` is an actual `Multi.Cfg 51 2`: `L` lists cells to the left nearest-first, and `R` includes the head. Unlisted cells are blank. `Reach` is `Multi.ReachesM M51.machine`, not a separate abstract execution relation.

`runCfg c n v` has the head on V's marker in state D8, with tape blocks `1^c 0 1^(n+1) 0 1^(v+1)`. Here `c` is the number of actual counter cells. The 95-step boot reaches `runCfg 4 3 3`. A fresh round n has `n + 1` counter cells; COUNT tests exhaustion after performing T and comparing, so a round without a return executes `n + 2` T steps. `iteration_prefix` and `round_advance` state this schedule symbolically.

The actual F1/F2 path after `v < n` restores the pointer and proceeds to COUNT, not immediately to NEXT. The proof follows the table, not the inaccurate summary comments in the Python builder.

## Proof components

| Module | Main results |
|---|---|
| `Tape.lean` | Symbolic scans, rewriting sweeps, tape-context and blank-extension lemmas |
| `Rows.lean` | Exhaustive equality with all 102 actual table entries; names for merged states |
| `Halve.lean` | `pairs`, `odd_copy`, `value_even`, `value_odd`, and `value_step` for every positive value and arbitrary left context |
| `Compare.lean` | Unbounded matched-hole invariant, unequal comparison restoring both blocks, and equality reaching the actual undefined transition |
| `Count.lean` | Counter deletion, exhaustion, nonhalting iteration, and immediate return detection |
| `Next.lean` | Unbounded N increment, V erasure, and copying N into both C and V |
| `Boot.lean` | Exact 95-transition blank-tape boot |
| `Halts.lean` | Positive-time progress, exact round-prefix invariant, soundness, completeness, and the halting equivalence |
| `Audit.lean` | Reproducible theorem signatures and transitive axiom reports |

The three merged states are used on their proved input symbols: V3b on zero for accumulator append and on one for odd-copy truncation; E2 on zero for even append and on one for the comparison marker; O5 on zero for odd-copy append and on one for counter deletion. No sampled state-merge assumption is used.

## Validation and trust

From `BusyBeaver/lean`:

```sh
lake build BBRank.WeakCollatz51.Halts BBRank.WeakCollatz51.Audit
lake env lean BBRank/WeakCollatz51/Audit.lean
```

Both the final equivalence and its symbolic machine macros compile. The final theorem's transitive axiom report is exactly `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. The latter comes only from finite table and boot certificates using `native_decide`; unbounded scans, copying, arithmetic, and the global simulation are proved by induction and theorem composition. There are no admitted proofs or custom axioms.

There are no remaining proof obligations for the stated halting equivalence. This does not decide weak Collatz or unconditionally decide whether the machine halts. Repository-wide imports, `Verified`, machine metadata, and the generated machine source were intentionally left unchanged.
