# Complete Markov65 halting proof

## Result

`BBRank.Markov65.halts_iff_not_markovUniqueness` in `Halts.lean` proves:

```lean
Multi.Halts BBRank.Markov65.M65.machine (by decide : 0 < 65) ↔ ¬ MarkovUniqueness
```

This is the global `MarkovUniqueness` imported through `BBRank.Markov.Conjecture`, not a restricted or redefined conjecture. The theorem has no additional hypotheses. `Check.lean` imports the complete proof, checks the exact statement, and prints its axiom dependencies.

## Proof coverage

| Files | Established behavior |
| --- | --- |
| `Macros.lean` | Identity with every row of the actual complete packed table; arbitrary-context symbolic zipper execution and unbounded scans |
| `Boot.lean`, `Startup.lean` | Literal six-step blank boot including the promoted shortcut; symbolic reconstruction to the first actual A_CHECK candidate |
| `Hit.lean` | Shared hit counter, both actual callers, positive Q/A restoration, fixed zero restoration including the one-cell-gap case, and the real undefined second-hit edge |
| `Saturate.lean` | Unbounded saturating A -= 2Q pass with every travelling Q hole restored |
| `Inner.lean`, `InnerSearch.lean`, `Candidate.lean` | Actual two-pointer decreasing-stride test, initial shortened stride, successful units, shortfall restoration, two-cell boundary movement, complete lower-root correctness, and both zero-hit outcomes |
| `Growth.lean`, `Underflow.lean`, `OuterStep.lean` | Positive-T growth, all strict-underflow cases, exact successful outer update, and mandatory zero-hit cleanup without a fake candidate call |
| `Capacity.lean`, `Geometry.lean` | Unbounded capacity extension, both incoming flags cleared, explicit blank free space, z² reconstruction, canonical capacity z²+z+3, and canonical arithmetic transitions |
| `Round.lean` | Finite complete outer rounds, earlier-index hit-flag invariant, and positive-length real round progress under uniqueness |
| `Search.lean` | Reachability of every finite round and every later valid outer index unless the machine has already halted; two distinct unordered hits force halting |
| `Halts.lean` | Both directions of the full blank-tape equivalence; nonhalting uses strict decrease of a putative finite halting time across positive-length actual round paths |

The parallel agent's `Arithmetic.lean` supplies the gap equations, discriminant margin, cutoff bounds, root uniqueness, and equivalence with the global conjecture. It was imported and compiled read-only; neither reserved arithmetic source file was edited.

## Trust boundary

The proof contains no `sorry`, custom axiom, assumed macro halting, assumed source-mask invariant, or source-to-packed quotient premise. All machine simulation theorems concern `M65.machine` directly. Native computation is confined to finite transition-table facts in `Machine65.lean` and `Macros.lean`; even blank boot is proved symbolically.

The final axiom audit printed exactly:

```text
[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

`Lean.ofReduceBool` is the expected trust dependency of the finite `native_decide` table checks. There is no `sorryAx` or conjecture axiom. In the Lean machine model the physical HALT edge is an undefined transition, so no post-HALT write or head position is asserted.

## Validation and integration

All 17 new Lean proof/check modules were recompiled in dependency order, together with the untouched generated machine and the read-only arithmetic dependency. Every compilation passed without diagnostics. `Check.lean` passed after the rebuild and printed the exact target theorem and axiom audit.

Every Lean/Lake command ran from `BusyBeaver/lean` with a 180-second outer timeout. Validation used a temporary build tree inside this owned subtree and read-only copies of cached Core/Markov objects, avoiding writes to global build metadata or other namespaces. Temporary validation objects were removed after the successful checks.

The integration entry point is `BBRank.Markov65.Halts`; the standalone verification target is `BBRank.Markov65.Check`. Normal parent integration can build that target using the project's existing Lake configuration. No project aggregator, `Verified` file, metadata, machine generator, machine source, or generated machine file was changed. There are no remaining proof gaps in the stated equivalence.
