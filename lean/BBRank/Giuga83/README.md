# Giuga83: verified frozen-table power-sum equivalence

The full conventional Giuga power-sum halting equivalence is proved for the unchanged 83-state, two-symbol blank-tape machine and builds with the pinned Lean `4.14.0-rc2`. The verified `hand-83` placement uses the same stored table as the historical finite tests. The compiled 187-state predecessor remains byte-for-byte unchanged and only tested; its status is not promoted by this proof.

## Main exported result

In namespace `BBRank.Giuga83`, `Statement.lean` proves:

```lean
theorem halts_iff_not_giuga :
    Multi.Halts M83.machine (by decide : 0 < 83) ↔ ¬ BBRank.Giuga.GiugaConjecture

theorem nonhalts_iff_giuga :
    ¬ Multi.Halts M83.machine (by decide : 0 < 83) ↔ BBRank.Giuga.GiugaConjecture

theorem halts_iff_divisor_witness :
    Multi.Halts M83.machine (by decide : 0 < 83) ↔
      ∃ n : ℕ, 2 ≤ n ∧ ¬ Nat.Prime n ∧ BBRank.Giuga.DivisorCriterion n

theorem halts_iff_not_divisorConjecture :
    Multi.Halts M83.machine (by decide : 0 < 83) ↔ ¬ BBRank.Giuga.DivisorConjecture

theorem nonhalts_iff_divisorConjecture :
    ¬ Multi.Halts M83.machine (by decide : 0 < 83) ↔ BBRank.Giuga.DivisorConjecture
```

`Halts.lean` proves the witness equivalence using the local, definitionally identical `MachineCriterion`. `Statement.lean` bridges to `BBRank.Giuga.DivisorCriterion` and composes the result with the independently proved `BBRank.Giuga.divisorConjecture_iff_giugaConjecture` from [Arithmetic.lean](../Giuga/Arithmetic.lean). Thus the endpoint is the full conventional conjecture, not merely an unconnected divisor criterion. For `n >= 2`, the zero term in Lean's `PowerSum` over `range n` vanishes, giving the conventional sum over `1,...,n-1`.

The generated theorem-signature inventory is in [SIGNATURES.md](SIGNATURES.md). [Check.lean](Check.lean) and [ArithmeticCheck.lean](../Giuga/ArithmeticCheck.lean) expose the machine and arithmetic axiom audits. The exported declarations in `Statement.lean` are the authoritative endpoints.

## Proof structure

| Modules | Proved behavior |
|---|---|
| `Machine83`, `Rows` | All 83 stored states and 166 entries, finite row correspondence, in-range targets, unique halt at `DIV_ZERO/0` |
| `Macros`, `Tape` | Actual-table steps, arbitrary-length scans, infinite blank tails, equal-first-step transport |
| `Pointer`, `Trial`, `Prime` | Unbounded primality/compositeness gadget, restored source block, untouched surrounding contexts; adapted from Legendre29 with the Giuga exit writes and state numbers |
| `Copy` | Travelling-hole copy, restored source, nonempty `BOOT1/1` overlay, clean initial divisor ring |
| `Boot` | Exactly 24 steps to clean `n=2,d=2`; no earlier halt and no earlier DIV state |
| `Modulo` | Total modular passes for arbitrary input/source lengths and modulus at least one, preserved quotient/source/right context, cyclic residue invariant and divisibility equivalence |
| `Division` | Total division including `d>n`, quotient appended only on wraps, source restored, exact conservation law, ceiling quotient, exact quotient for divisors |
| `Cleanup` | Arbitrary quotient erasure; nondivisor shrinking; every pointer position and both marker values cleaned on rejection; candidate increment by exactly one |
| `Stage`, `PrimeStage` | Actual `q=1` rejection; both modular conditions; first-pass marker installation and ring decrement; second-pass marker erasure and complete quotient cleanup |
| `Divisor` | Total complete divisor decision, composite skips, nondivisor skips, and the two-transition accepting endpoint |
| `Candidate` | All divisors down to one; acceptance exactly for a composite satisfying the criterion; rejection and positive-time increment otherwise |
| `Halts` | Every candidate `2,3,4,...` before the first witness, including evens; elapsed time unbounded; no hidden halt between checkpoints; both directions of the halting equivalence |
| `Giuga/Arithmetic` | Squarefreeness and both prime-divisor conditions equivalent to the power-sum congruence; `DivisorConjecture` equivalent to `GiugaConjecture` |
| `Statement` | Actual-table divisor witness theorem and its composition with the arithmetic equivalence; `halts_iff_not_giuga` and `nonhalts_iff_giuga` |

The actual reduced table's overlays are handled symbolically: local execution proofs establish the input symbol required by each shared physical state. They do not assume a general raw-to-reduced simulation contract or justify a row by its absence from a bounded run. The `g0/0` boot reuse, all eight disjoint-symbol pairs, and the `NEW_N`/`BOOT1` sharing are covered by the concrete execution paths.

Configurations use mathlib's infinite tape through `Multi.Cfg`; they are not finite list simulators. The zipper representation has no absolute origin, so translating a complete physical configuration does not change its represented machine behavior. Arbitrary contexts are preserved in the local scan, ring, copy, and primality lemmas. Cleanup and outer-loop configurations explicitly normalize erased scratch to infinite blanks.

The composite gadget lemma continues through the `SHRINK_END` scan to the restored block's right separator; it is not a claim that this is the first entry into that state. This gives the exact starting configuration needed by the subsequent shrink proof.

## Stored HALT convention

The stored file uses `0 R HALT`. As elsewhere in `Core.Multi`, this is encoded as an undefined transition (`none`). All nonhalting writes/moves and the halting event are represented, and `accept_two` proves the two-transition endpoint in this convention. `Multi` does not retain a post-halt configuration and therefore does not record the stored instruction's final right move. No theorem here claims to reconstruct the Python simulator's post-halt head position.

## Trust and computation boundary

The full machine theorem `halts_iff_not_giuga` uses only `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. The arithmetic power-sum/divisor equivalence uses only `propext`, `Classical.choice`, and `Quot.sound`, with no native-decision dependency. There are no custom axioms, `sorryAx`, admitted execution contracts, or assumed totality results. `Lean.ofReduceBool` is the pinned Lean version's native-decision trust boundary. Native decisions are confined to finite table certificates and the 24-step boot, including its strict prefixes. All unbounded execution is proved using symbolic steps, induction, `Multi.ReachesM`, and deterministic step composition/halting absorption.

The filesystem correspondence between the Lean literal and the `.tm` file is checked by `tests/test_giuga_lean_table.py`; Lean then checks the symbolic rows against that literal. `generate_table.py` only reads the frozen `.tm` and regenerates the two local table modules. It does not load or run the Python builder.

## Building and checking

From `lean/`:

```sh
lake build BBRank.Giuga83.Statement BBRank.Giuga83.Check BBRank.Giuga.ArithmeticCheck
lake build BBRank.Verified
```

`Check.lean` prints the axiom dependencies of every public theorem here; `BBRank.Verified` guards `halts_iff_not_giuga` and `divisorCriterion_iff_dvd_powerSum_add_one` with `#guard_msgs`. Build warnings come from the shared `Core.Tape` and `Core.Framework` modules, not from this development.

From the repository root, `python -m pytest tests/test_giuga_lean_table.py tests/test_tm_to_lean.py -q` checks that `Machine83.lean` is exactly the stored `.tm` file. Finite regressions of the machine itself live in `tests/test_giuga_hand.py` and are documented in [DESIGN.md](../../../problems/giuga/DESIGN.md); they are evidence about the same table, not premises of the proof.

To regenerate after a table change, run `python BBRank/Giuga83/generate_table.py` from `lean/` and rebuild; run `python BBRank/Giuga83/audit.py` after changing theorem declarations to refresh `SIGNATURES.md` and `Check.lean`. Changing the stored table requires rebuilding the proofs, not merely updating a status flag.

## Scope

The result verifies the machine's correspondence to Giuga's conjecture in its conventional power-sum form; it does not settle the conjecture, exhibit a counterexample, or claim state-count minimality. The preserved 187-state compiler predecessor (`tme-187`) remains tested only.
