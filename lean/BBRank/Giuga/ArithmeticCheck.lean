import BBRank.Giuga.Arithmetic
import Mathlib.Tactic.IntervalCases

/-! Kernel-checked arithmetic regressions and axiom reports, independent of Giuga83 and all machine tables. -/

namespace BBRank.Giuga.ArithmeticCheck

open BBRank.Giuga

example : PowerSum 2 = 1 := by decide
example : PowerSum 3 = 5 := by decide
example : (PowerSum 4 + 1) % 4 = 1 := by decide
example : DivisorCriterion 2 := prime_divisorCriterion (by decide)
example : DivisorCriterion 3 := prime_divisorCriterion (by decide)
example : DivisorCriterion 5 := prime_divisorCriterion (by decide)
example : 2 ∣ PowerSum 2 + 1 := prime_dvd_powerSum_add_one (by decide)
example : 3 ∣ PowerSum 3 + 1 := prime_dvd_powerSum_add_one (by decide)


/-- The ordinary Giuga condition alone is not the criterion for Giuga's conjecture. -/
theorem thirty_ordinary_quotient_condition :
    ∀ p : ℕ, Nat.Prime p → p ∣ 30 → p ∣ (30 / p - 1) := by
  intro p hp hpn
  have hle : p ≤ 30 := Nat.le_of_dvd (by decide) hpn
  interval_cases p <;> norm_num at hp hpn ⊢
  all_goals exact absurd hp (by decide)

example : Squarefree 30 :=
  squarefree_of_quotient_condition (by decide) thirty_ordinary_quotient_condition

theorem thirty_fails_korselt : ¬ (3 - 1) ∣ (30 / 3 - 1) := by decide

theorem thirty_not_divisorCriterion : ¬ DivisorCriterion 30 := by
  intro h
  exact thirty_fails_korselt (h 3 (by decide) (by decide)).2

theorem thirty_not_powerSum_congruence : (PowerSum 30 + 1) % 30 ≠ 0 := by
  intro h
  exact thirty_not_divisorCriterion ((divisorCriterion_iff_powerSum_mod_eq_zero (by decide)).mpr h)

/-- Prime squares cannot satisfy the power-sum congruence. -/
example : ¬ 4 ∣ PowerSum 4 + 1 := by
  intro h
  have hs := powerSum_squarefree (by decide) h
  exact Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide) (by decide)

#print axioms quotient_korselt_iff
#print axioms divisorCriterion_iff_quotient_and_korselt
#print axioms quotient_not_dvd
#print axioms squarefree_of_quotient_condition
#print axioms divisorCriterion_squarefree
#print axioms prime_divisorCriterion
#print axioms squarefree_dvd_iff
#print axioms finiteField_sum_pow
#print axioms zmod_sum_range_prime
#print axioms zmod_sum_range_mul
#print axioms powerSum_cast_prime
#print axioms prime_dvd_powerSum_add_one_iff
#print axioms divisorCriterion_iff_dvd_powerSum_add_one
#print axioms divisorCriterion_iff_powerSum_mod_eq_zero
#print axioms powerSum_squarefree
#print axioms prime_dvd_powerSum_add_one
#print axioms divisorConjecture_iff_giugaConjecture
#print axioms thirty_ordinary_quotient_condition
#print axioms thirty_not_divisorCriterion
#print axioms thirty_not_powerSum_congruence

end BBRank.Giuga.ArithmeticCheck
