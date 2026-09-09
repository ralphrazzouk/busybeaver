import BBLadder.Markov.Refine156
import BBLadder.Brocard.Refine114
import BBLadder.Legendre.Refine129
import BBLadder.OddPerfect.Refine121

/-!
# Axiom checks for the verified two-symbol placements

These checks pin the permitted axiom dependencies of the completed halting equivalences. A new dependency such as `sorryAx` or a custom axiom makes the build fail. `Lean.ofReduceBool` is intentional: the table and boot certificates use `native_decide`, so these proofs also trust Lean's native evaluation machinery, not just kernel reduction.

Build this module directly with `lake build BBLadder.Verified` to check the completed placements without importing the unrelated `Main349` placeholder.
-/

/-- info: 'BBLadder.Markov.F156.halts_iff_not_uniqueness' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBLadder.Markov.F156.halts_iff_not_uniqueness

/-- info: 'BBLadder.Brocard.F114.halts_iff_not_brocard' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBLadder.Brocard.F114.halts_iff_not_brocard

/-- info: 'BBLadder.Legendre.F129.halts_iff_not_legendre' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBLadder.Legendre.F129.halts_iff_not_legendre

/-- info: 'BBLadder.OddPerfect.Program.halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBLadder.OddPerfect.Program.halts_iff

/-- info: 'BBLadder.OddPerfect.F121.halts_iff_odd_perfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBLadder.OddPerfect.F121.halts_iff_odd_perfect

/-- info: 'BBLadder.OddPerfect.F121.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBLadder.OddPerfect.F121.halts_iff_exists_odd_natPerfect

namespace BBLadder.OddPerfect

example : properSum 1 = 0 := by decide
example : ¬ Perfect 1 := by unfold Perfect; decide
example : properSum 6 = 6 := by decide
example : properSum 28 = 28 := by decide
example : properSum 9 = 4 := by decide

example : Multi.Halts M121.machine (by decide) ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n :=
  F121.halts_iff_exists_odd_natPerfect

end BBLadder.OddPerfect
