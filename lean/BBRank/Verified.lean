import BBRank.Markov.Refine156
import BBRank.Markov140.Refine140
import BBRank.Markov65.Halts
import BBRank.Brocard.Refine114
import BBRank.Brocard98.Refine98
import BBRank.Legendre.Refine129
import BBRank.Legendre97.Refine97
import BBRank.OddPerfect.Refine121
import BBRank.OddPerfect116.Refine116
import BBRank.OddPerfect96.Refine96
import BBRank.WeakCollatz.Refine101
import BBRank.Legendre29.Halts
import BBRank.OddPerfect43.Halts
import BBRank.OddPerfect34.Halts
import BBRank.OddPerfect30.Halts
import BBRank.OddPerfect29.Halts
import BBRank.Brocard51.Main
import BBRank.WeakCollatz51.Halts
import BBRank.WeakCollatz43.Halts
import BBRank.Oppermann29.Halts
import BBRank.Lemoine31.Halts
import BBRank.Giuga83.Statement
import BBRank.Zaremba76.ContinuedFraction
import BBRank.Legendre26.Halts
import BBRank.Oppermann28.Halts
import BBRank.Lemoine29.Halts
import BBRank.Giuga82.Statement
import BBRank.Quasiperfect30.Cattaneo
import BBRank.AlmostPerfect30.Halts
import BBRank.GoldbachOther42.Halts
import BBRank.OddMultiperfect31.Halts

/-!
# Axiom checks for the verified two-symbol placements

These checks pin the permitted axiom dependencies of the completed halting equivalences. A new dependency such as `sorryAx` or a custom axiom makes the build fail. The thirteen current endpoints (Legendre26, Oppermann28, OddPerfect29, OddMultiperfect31, Quasiperfect30, AlmostPerfect30, Lemoine29, GoldbachOther42, WeakCollatz43, Brocard51, Markov65, Zaremba76, Giuga82) prove their finite table and boot certificates with `decide!`, so the kernel checks them and their trust base is the three standard axioms. The verified predecessors still use `native_decide`, so `Lean.ofReduceBool` is intentional for them: they also trust Lean's native evaluation machinery, not just kernel reduction.

Build this module directly with `lake build BBRank.Verified` to check the completed placements without importing the unrelated `Main349` placeholder.
-/

/-- info: 'BBRank.Markov.F156.halts_iff_not_uniqueness' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Markov.F156.halts_iff_not_uniqueness

/-- info: 'BBRank.Markov65.halts_iff_not_markovUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Markov65.halts_iff_not_markovUniqueness

/-- info: 'BBRank.Markov140.F140.halts_iff_not_uniqueness' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Markov140.F140.halts_iff_not_uniqueness

/-- info: 'BBRank.Brocard.F114.halts_iff_not_brocard' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Brocard.F114.halts_iff_not_brocard

/-- info: 'BBRank.Brocard98.Program.halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Brocard98.Program.halts_iff

/-- info: 'BBRank.Brocard98.F98.halts_iff_not_brocard' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Brocard98.F98.halts_iff_not_brocard

/-- info: 'BBRank.Legendre.F129.halts_iff_not_legendre' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Legendre.F129.halts_iff_not_legendre

/-- info: 'BBRank.Legendre97.Program.halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Legendre97.Program.halts_iff

/-- info: 'BBRank.Legendre97.F97.halts_iff_not_legendre' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Legendre97.F97.halts_iff_not_legendre

/-- info: 'BBRank.OddPerfect.Program.halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect.Program.halts_iff

/-- info: 'BBRank.OddPerfect.F121.halts_iff_odd_perfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect.F121.halts_iff_odd_perfect

/-- info: 'BBRank.OddPerfect.F121.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect.F121.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.OddPerfect116.F116.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect116.F116.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.OddPerfect96.Program.halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect96.Program.halts_iff

/-- info: 'BBRank.OddPerfect96.F96.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect96.F96.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.WeakCollatz.weakCollatz_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.WeakCollatz.weakCollatz_iff

/-- info: 'BBRank.WeakCollatz.F101.halts_iff_not_weakCollatz' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.WeakCollatz.F101.halts_iff_not_weakCollatz

/-- info: 'BBRank.Legendre29.halts_iff_not_legendre' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Legendre29.halts_iff_not_legendre

/-- info: 'BBRank.OddPerfect29.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect29.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.OddPerfect30.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect30.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.OddPerfect34.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect34.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.OddPerfect43.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect43.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.Brocard51.halts_iff_not_brocard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Brocard51.halts_iff_not_brocard

/-- info: 'BBRank.WeakCollatz43.T_cycle_large_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.WeakCollatz43.T_cycle_large_strong

/-- info: 'BBRank.WeakCollatz43.halts_iff_not_weakCollatz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.WeakCollatz43.halts_iff_not_weakCollatz

/-- info: 'BBRank.WeakCollatz51.halts_iff_not_weakCollatz' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.WeakCollatz51.halts_iff_not_weakCollatz

/-- info: 'BBRank.Oppermann.conjecture_iff_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Oppermann.conjecture_iff_good

/-- info: 'BBRank.Oppermann29.halts_iff_not_oppermann' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Oppermann29.halts_iff_not_oppermann

/-- info: 'BBRank.Lemoine.conjecture_iff_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Lemoine.conjecture_iff_good

/-- info: 'BBRank.Lemoine31.halts_iff_not_lemoine' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Lemoine31.halts_iff_not_lemoine

/-- info: 'BBRank.Giuga.divisorCriterion_iff_dvd_powerSum_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Giuga.divisorCriterion_iff_dvd_powerSum_add_one

/-- info: 'BBRank.Giuga83.halts_iff_not_giuga' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Giuga83.halts_iff_not_giuga

/-- info: 'BBRank.Zaremba76.zarembaBound5_iff_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Zaremba76.zarembaBound5_iff_cf

/-- info: 'BBRank.Zaremba76.halts_iff_not_zarembaCF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Zaremba76.halts_iff_not_zarembaCF

/-- info: 'BBRank.Legendre26.halts_iff_not_legendre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Legendre26.halts_iff_not_legendre

/-- info: 'BBRank.Oppermann28.halts_iff_not_oppermann' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Oppermann28.halts_iff_not_oppermann

/-- info: 'BBRank.Lemoine29.halts_iff_not_lemoine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Lemoine29.halts_iff_not_lemoine

/-- info: 'BBRank.Giuga82.halts_iff_not_giuga' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Giuga82.halts_iff_not_giuga

namespace BBRank.OddPerfect

example : properSum 1 = 0 := by decide
example : ¬ Perfect 1 := by unfold Perfect; decide
example : properSum 6 = 6 := by decide
example : properSum 28 = 28 := by decide
example : properSum 9 = 4 := by decide

example : Multi.Halts M121.machine (by decide) ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n :=
  F121.halts_iff_exists_odd_natPerfect

/-- The 116-state machine decides the same statement. -/
example : Multi.Halts BBRank.OddPerfect116.M116.machine (by decide) ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n :=
  BBRank.OddPerfect116.F116.halts_iff_exists_odd_natPerfect

/-- And the 96-state machine. -/
example : Multi.Halts BBRank.OddPerfect96.M96.machine (by decide) ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n :=
  BBRank.OddPerfect96.F96.halts_iff_exists_odd_natPerfect

end BBRank.OddPerfect

/-- info: 'BBRank.Quasiperfect30.halts_iff_exists_odd_quasiperfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Quasiperfect30.halts_iff_exists_odd_quasiperfect

/-- info: 'BBRank.AlmostPerfect30.halts_iff_exists_odd_almostPerfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.AlmostPerfect30.halts_iff_exists_odd_almostPerfect

/-- info: 'BBRank.GoldbachOther42.halts_iff_not_onlyTwoExceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.GoldbachOther42.halts_iff_not_onlyTwoExceptions

/-- info: 'BBRank.OddMultiperfect31.halts_iff_exists_odd_multiperfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddMultiperfect31.halts_iff_exists_odd_multiperfect

/-- info: 'BBRank.Quasiperfect30.halts_iff_exists_quasiperfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Quasiperfect30.halts_iff_exists_quasiperfect
