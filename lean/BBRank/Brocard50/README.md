# Brocard50: compiled symbolic proofs and an overshoot obstruction

The proof modules in this directory refer to `BBRank.Brocard50.M50.machine`, the actual 50-state, two-symbol table generated from `problems/brocard/machines/brocard_hand50.tm`. `Machine50.lean` is not modified. No files outside this proof namespace are changed by this development, apart from normal Lean build products.

## Result

**The intended factorial-round invariant fails on a path now proved reachable from the actual blank tape. No Brocard halting equivalence, or counterexample to such an equivalence, is claimed.** `EarlyRounds.blank_reaches_sixth` connects the symbolic boot to the intended sixth-round layout (`n = 6`, `F = 720`). Composing it with the existing overshoot results gives `blank_reaches_bad_multiply`, reaching OA with a 22-cell counter and a 697-cell source, and `blank_reaches_bad_reset`, reaching HA with a 23-cell counter and a 16031-cell payload. The original six-cell block is still present beyond another separator. All theorem names are in the namespace `BBRank.Brocard50`; `EarlyRounds` denotes the file, not a nested namespace.

These are applications of universally quantified machine macros, not results of executing a large finite run in `native_decide`. The new blank-tape theorems have no abstract-seed or trace assumptions. `EarlyRounds.lean` proves ordinary overshoot cleanup, the two exact-hit rejections needed at n = 4 and n = 5, and each of the first five round transitions, then composes them with the existing symbolic boot and sixth-round defect. No new native evaluation or boot certificate was added. The earlier diagnostic transition counts are no longer needed to justify reachability.

The local defect is that HA creates a travelling hole before Q. If HE sees the end blank, NA fills Q, but nothing restores that earlier hole. NF stops at the surviving hole, NG stops at the original n/B separator, and OA consequently copies the wrong two blocks. This is a failure of the intended simulation invariant, not a proof of the negation of the mathematical statement `Halts machine ↔ ¬ BrocardConjecture`; an accidental halting equivalence has not been ruled out.

## Representation

All names below are in `BBRank.Brocard50`.

- `ones n` is `List.replicate n (1 : Fin 2)`.
- `cfg q L R : Multi.Cfg 50 2` uses the original quotient-valued `Turing.Tape.mk₂ L R`; `L` is nearest-cell first and `R` includes the head. Unlisted cells are blank.
- `Runs a b` abbreviates `Multi.ReachesM M50.machine a b` and therefore means actual reachability in finitely many original-model machine steps.
- State numbers used in the main interfaces are HA = 1, EX0 = 16, OA = 35, OC = 37, and C8 = 26.

`Basic.table_eq` checks all 100 entries of a convenient decoded table against the generated machine. This finite equality is the only new use of `native_decide`. The symbolic lemmas do not assume the builder's sampled state merges preserve behavior; they execute the merged table directly, with the read symbols determined by the displayed tape layouts.

## Main compiled theorem signatures

### Actual blank-tape reachability

```lean
theorem blank_reaches_sixth :
    Multi.ReachesM M50.machine (Multi.init (by decide : 0 < 50))
      (cfg 1 (0 :: ones 6) (0 :: 0 :: ones 720))

theorem blank_reaches_bad_multiply :
    Multi.ReachesM M50.machine (Multi.init (by decide : 0 < 50))
      (cfg 35 (0 :: ones 6) (ones 22 ++ 0 :: ones 697))

theorem blank_reaches_bad_reset :
    Multi.ReachesM M50.machine (Multi.init (by decide : 0 < 50))
      (cfg 1 (0 :: (ones 23 ++ 0 :: ones 6)) (0 :: 0 :: ones 16031))
```

The bridge in `EarlyRounds.lean` is `boot → round_one → round_two → round_three → round_four → round_five`. The successive fresh-round payloads are 1, 2, 6, 24, 120, and 720. Rounds 1 and 2 take the one-cell and two-cell outer-overshoot paths. Round 3 uses one complete nonexact square pass, one travelling hole, and outer overshoot. Rounds 4 and 5 use respectively three and nine nonexact passes, then the corresponding travelling-hole loops, an exact hit, and the explicitly proved small-counter rejection. All multiplication loops are applications of the unbounded `multiply` theorem.

### Full nonexact square passes

```lean
theorem square_passes (t r : ℕ) (L : Bits) :
    Runs (cfg 1 (0 :: L) (0 :: 0 :: ones (t * (t + 2) + (r + 1))))
      (cfg 1 (0 :: L) (ones t ++ 0 :: (ones (t * (t + 1)) ++ 0 :: ones (r + 1))))
```

This is an unbounded induction over complete machine passes, including both pointers. The separate identity `square_invariant` proves `t + t * (t + 1) + r + 1 = (t + 1)^2 + r`. `square_hole`, `square_holes`, and `square_holes_prefix` prove the inner travelling-hole behavior. `square_exact` proves the final three-cell advance and entry to EX0 on an exact hit; it does not prove the subsequent eight-cell guard.

### Full multiplication and reset

```lean
theorem multiply (n f : ℕ) (L : Bits) :
    Runs (cfg 35 L (ones n ++ 0 :: (ones f ++ [0])))
      (cfg 1 (0 :: (ones (n + 1) ++ L)) (0 :: 0 :: ones ((n + 1) * f)))
```

`copy_hole`, `copy_source`, `multiply_hole`, and `multiply_copies` prove the two nested loops by induction; `finalize` proves the return to the two-pointer layout. This interface is correct when OA receives the displayed layout. The overshoot defect is in reaching that interface with the intended n and F.

### General incorrect inner-overshoot behavior

```lean
theorem inner_overshoot (h t u : ℕ) (L : Bits) :
    Runs (cfg 1 (ones h ++ 0 :: L) (ones (t + 1) ++ 0 :: (ones u ++ [0, 1])))
      (cfg 35 (0 :: L) (ones h ++ 0 :: ones (t + u + 1)))
```

### Sixth-round regression

```lean
theorem sixth_round_bad_multiply :
    Runs (cfg 1 (0 :: ones 6) (0 :: 0 :: ones 720))
      (cfg 35 (0 :: ones 6) (ones 22 ++ 0 :: ones 697))

theorem sixth_round_bad_reset :
    Runs (cfg 1 (0 :: ones 6) (0 :: 0 :: ones 720))
      (cfg 1 (0 :: (ones 23 ++ 0 :: ones 6)) (0 :: 0 :: ones 16031))
```

`Boot.boot` is named `BBRank.Brocard50.boot`: it proves the eleven-transition blank-tape initialization to `cfg 1 [0, 1] [0, 0, 1]`, using symbolic one-step proofs. `Checks.step_none_iff` is named `BBRank.Brocard50.step_none_iff`: it proves, for every original-model configuration c, `Multi.step M50.machine c = none ↔ c.q = 26 ∧ c.Tape.head = 1`.

## Remaining obligations

There is no remaining abstract-seed reachability obligation for the displayed defect: `blank_reaches_bad_reset` discharges it.

1. Address the inner-overshoot defect before attempting the intended factorial-round simulation. The existing immutable table cannot satisfy the expected overshoot-to-`(n, F)` multiplication-layout lemma on the now-proved-reachable path. The suggestion below has not been applied.
2. Prove the complete exact-hit guard for general n and the remaining overshoot branches. The final P advance to EX0, the unique undefined row, and the exact-hit rejection paths for n = 4 and n = 5 are proved; no general eight-cell-guard correctness theorem is claimed.
3. Establish a correct global representation invariant, exhaustive round outcomes, progress sufficient to exclude hidden intermediate halts, and the arithmetic soundness/completeness link to the existing Brocard conjecture definition. Neither direction of the blank-tape halting equivalence is supplied.

## Local repair suggestion only

A straightforward local repair uses one new state, `RECOVER_Q`, and changes only the two inner-overshoot targets:

```text
HD        0 → 0 L RECOVER_Q
HE        0 → 0 L RECOVER_Q
RECOVER_Q 1 → 1 L RECOVER_Q
RECOVER_Q 0 → 1 L NA
```

The new state scans left over ones to Q, fills Q, and moves left into the existing NA state. NA then scans to the still-open travelling hole, fills it, and returns right through NC to the existing end cleanup. Thus both Q and the travelling hole are filled before the last two cells are cleared. Ordinary PF2/PF3/PF4 overshoot paths need not change.

This gives a 51-state repair proposal without another merge. It is not a proof that an additional state is necessary: no 50-state repair or minimum-state lower bound has been established. An in-memory hypothetical patch was tested on 384 local seeds spanning n = 1..3, processed-prefix length h = 0..3, remaining-Q-prefix length t = 0..3, gap u = 0..3, and zero or one cells after P. Every seed reached the correct OA layout within 49 transitions. Those tests support only the local suggestion; the patched machine has not been formally verified, emitted, or substituted for `M50.machine`.

## Validation

From `BusyBeaver/lean`:

```sh
lake build BBRank.Brocard50.Checks
```

This builds `Machine50`, `Basic`, `Boot`, `Square`, `Multiply`, `Overshoot`, `EarlyRounds`, and `Checks`. Both `lake env lean BBRank/Brocard50/EarlyRounds.lean` and the targeted Lake build completed successfully on the pinned Lean 4.14.0-rc2 toolchain, using a 180-second bound for each command. The only reported warning was the pre-existing unused `h` in `BBRank/Core/Tape.lean`. The source machine, root imports, and metadata were not changed.

`Checks.lean` prints the axiom dependencies of the principal results. All reported exactly `[propext, Lean.ofReduceBool, Quot.sound]`: `Lean.ofReduceBool` is inherited from the finite table check. There are no `sorry` proofs, custom axiom declarations, assumed merge-correctness facts, or assumed halting equivalences in the new modules.
