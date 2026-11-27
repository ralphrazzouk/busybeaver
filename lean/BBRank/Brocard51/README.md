# Brocard51: complete concrete-machine halting equivalence

The endpoint in `Main.lean`, namespace `BBRank.Brocard51`, is:

```lean
theorem halts_iff_not_brocard :
    Multi.Halts M51.machine (by decide : 0 < 51) ↔
      ¬ BBRank.Brocard.BrocardConjecture
```

This is a theorem about the actual generated table in `Machine51.lean`, not an assumed simulation interface or a theorem about the former 50-state machine. The conjecture is the existing definition in `BBRank/Brocard/Program.lean`: `∀ n m : ℕ, 8 ≤ n → n.factorial + 1 ≠ m * m`. There are no remaining obligations for this endpoint. It proves an equivalence, not either side of Brocard's open conjecture.

`Machine51.lean` is unchanged. The original `Brocard50` namespace and its reachable-bad-reset proofs are also unchanged. No root imports, verification registry, metadata, or external tests are modified here.

## Proof organization

| Module | Proved content |
|---|---|
| `Basic.lean` | Equality of all 102 actual table entries with the decoded proof table; original-model zipper configurations; symbolic single steps and unbounded scans |
| `Boot.lean` | The actual eleven-transition blank-tape boot to n = 1, F = 1, by symbolic steps |
| `Square.lean` | Travelling-hole P advancement, arbitrary hole prefixes, exact-hit entry, and complete nonexact square passes |
| `Multiply.lean` | Both nested copy loops, multiplication by n + 1, and final pointer reset, for arbitrary natural-number block lengths |
| `Cleanup.lean` | Ordinary cleanup, one-cell and two-cell outer overshoot, and the return path after a rejected exact hit |
| `Repair.lean` | RECOVER_Q restores Q and then the travelling hole; both HD and HE overshoot exits; zero-cell outer overshoot; exhaustive unbounded underflow |
| `Guard.lean` | Actual counter-chain rejection for every 1 ≤ n < 8 and halting for every n ≥ 8, with arbitrary outside tape |
| `Round.lean` | Termination and exhaustive outcomes of the square test; factorial preservation; the small arithmetic solutions n = 4, 5, 7 |
| `Main.lean` | Positive time between successive rounds, global blank-tape representation, and both directions of the halting equivalence |
| `Checks.lean` | Endpoint type check and axiom-dependency audit of the principal lemmas |

The proof patterns in `Basic`, `Boot`, `Square`, `Multiply`, and portions of `Cleanup` were copied and re-proved in the new namespace. No module imports `BBRank.Brocard50`, and no M50 execution claim is treated as an M51 claim.

## Actual configurations and invariant

`cfg q L R : Multi.Cfg 51 2` uses the original `Turing.Tape.mk₂ L R`. The left list is nearest-cell first; the right list includes the head. Unlisted cells are blank. `ones n` is `List.replicate n (1 : Fin 2)`, and `Runs` abbreviates `Multi.ReachesM M51.machine`.

```lean
def roundCfg (n f : ℕ) : Multi.Cfg 51 2 :=
  cfg 1 (0 :: ones n) (0 :: 0 :: ones f)

def testCfg (n t r : ℕ) : Multi.Cfg 51 2 :=
  cfg 1 (0 :: ones n)
    (ones t ++ 0 :: (ones (t * (t + 1)) ++ 0 :: ones r))
```

At a test entry, `r > 0` and `f = t * (t + 2) + r`, equivalently `f + 1 = (t + 1)^2 + r`. A complete pass consumes `2*t + 3` cells. If more cells remain, the suffix strictly decreases and the same invariant holds for t + 1. Exact exhaustion reaches the counter guard. Underflow puts f unchanged into the multiplication interface; lying strictly between consecutive squares rules out a missed solution.

## Repair verification

`recover_Q` proves the new state's behavior directly from the 51-state table: it fills Q and enters NA on the left, where NA finds and restores the travelling hole before the usual cleanup. `inner_zero` proves the HD exit and `inner_one` proves the HE exit. Both are universally quantified in the counter, processed prefix, remaining prefix, and Q–P gap; they are not bounded test certificates.

`underflow` inducts over the remaining travelling-hole count and exhausts every suffix length below the next odd increment. Its auxiliary condition `h ≤ u` is true at every fresh test entry and preserved by each hole step; together with a positive total payload, it ensures the final zero-cell outer overshoot has a nonempty gap. The two repaired inner cases and all three outer cases preserve the original f for multiplication.

## Round and global interfaces

```lean
theorem factorial_round (n : ℕ) (hn : 1 ≤ n) :
    (BBRank.Brocard.CounterexampleAt n → Stops (roundCfg n n.factorial)) ∧
    (¬ BBRank.Brocard.CounterexampleAt n →
      Runs (roundCfg n n.factorial)
        (roundCfg (n + 1) (n + 1).factorial))
```

`Stops c` means `∃ m, Multi.steps M51.machine m (some c) = none`. The machine's small-n guard is proved independently of the arithmetic classification below eight. `square_below_eight` additionally proves that the only solutions for 1 ≤ n < 8 are 4, 5, and 7, using kernel-checked arithmetic rather than native run evaluation.

`round_ne` distinguishes successive counters by a cell of the original quotient tape, irrespective of their payloads. This upgrades round reachability to positive-step reachability. `represented i` consequently reaches `(i + 1, (i + 1)!)` in at least i machine transitions whenever the first i counters are not counterexamples. It rules out an intermediate machine halt under Brocard's conjecture by determinism and absorption of `none`. Conversely, the least counterexample is reached by the same representation theorem and its exact-hit guard halts.

## Validation and trust audit

From `BusyBeaver/lean`, with a 180-second bound per command:

```sh
lake env lean BBRank/Brocard51/Main.lean
lake build BBRank.Brocard51.Checks
```

Both completed successfully on the pinned Lean 4.14.0-rc2 toolchain. The final targeted build included every module listed above. The only reported warning was the existing unused variable `h` in `BBRank/Core/Tape.lean`.

`Checks.lean` reports the endpoint's dependencies as:

```text
[propext, Classical.choice, Quot.sound]
```

`Basic.table_eq`, the finite check of the actual 102-entry table, is decided by the kernel (`decide!`), so `Lean.ofReduceBool` does not occur. There is no evaluation of any machine run, bounded or unbounded, in the added proof modules. The boot and short guard paths use symbolic one-step proofs. There are no `sorry` or `admit` proofs, custom axiom declarations, assumptions about state-merge safety, assumed macros, or assumed halting equivalences.
