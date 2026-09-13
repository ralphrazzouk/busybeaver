import BBRank.Markov65.Arithmetic

/-! Kernel-checked boundary cases and dependency checks for the arithmetic refinement. No machine table or machine proof is imported. -/

namespace BBRank.Markov65.ArithmeticCheck

open BBRank.Markov65.Arithmetic

-- The first round includes the diagonal solution `(1, 1, 2)`.
example : qval 2 1 = 4 ∧ aval 2 1 = 0 ∧ Cutoff 2 1 := by decide
example : GapHit (qval 2 1) (aval 2 1) := by decide
example : 4 * aval 2 1 + 16 = (qval 2 1) ^ 2 := by decide

-- Genuine gap roots for `(1, 2, 5)`, `(1, 5, 13)` and `(2, 5, 29)`.
example : GapHit (qval 5 1) (aval 5 1) := by decide
example : GapHit (qval 13 1) (aval 13 1) := by decide
example : GapHit (qval 29 2) (aval 29 2) := by decide
example : ∃ y, MarkovTriple 2 y 29 :=
  (existsMarkovTriple_iff (by decide) (by decide)).mpr (by decide)
example : ¬ GapHit (qval 3 1) (aval 3 1) := by decide

-- A zero produced by saturating subtraction is not a hit outside the cutoff.
example : aval 5 2 = 0 ∧ GapHit (qval 5 2) (aval 5 2) ∧ ¬ Cutoff 5 2 := by decide
example : ¬ ∃ y, MarkovTriple 2 y 5 := by
  rw [existsMarkovTriple_iff (by decide) (by decide)]
  decide

-- One successful outer update followed by cutoff underflow.
example : aval 13 1 = 132 ∧ qval 13 1 = 37 ∧ coef 13 = 37 := by decide
example : aval 13 2 = 21 ∧ qval 13 2 = 74 ∧ Cutoff 13 2 := by decide
example : aval 13 2 < 2 * qval 13 2 + coef 13 := by decide
example (x y : ℕ) (hx : 2 < x) : ¬ MarkovTriple x y 13 :=
  no_markovTriple_after_underflow (by decide) (by decide) (by decide) hx

-- Both parity cases, the top of the parabola, and a target strictly between sums.
example : strideSum 10 4 = 24 := by decide
example : strideSum 9 4 = 20 := by decide
example : strideSum 9 5 = 20 := by decide
example : GapHit 10 25 ∧ GapHit 9 20 := by decide
example : ¬ GapHit 10 26 ∧ ¬ GapHit 9 21 := by decide
example : ¬ GapHit 10 17 := by decide
example : gapSearch 0 0 = true ∧ gapSearch 1 1 = false := by decide
example : gapSearch 10 25 = true ∧ gapSearch 10 26 = false := by decide
example : gapSearch 9 20 = true ∧ gapSearch 9 21 = false := by decide
example : gapSearch (qval 29 2) (aval 29 2) = true := by decide

#print axioms existsMarkovTriple_iff
#print axioms markovTriple_y_unique
#print axioms markovUniqueness_iff_gap
#print axioms counterexampleAt_iff_gap
#print axioms aval_succ
#print axioms no_markovTriple_after_underflow
#print axioms strideSum_eq
#print axioms gap_loop_step
#print axioms gap_loop_miss
#print axioms gap_loop_residual_decreases
#print axioms gapSearch_correct

end BBRank.Markov65.ArithmeticCheck
