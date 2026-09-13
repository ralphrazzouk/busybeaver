import BBRank.OddPerfect43.Round
import BBRank.OddPerfect.Program

/-! Identification of the actual round's subtraction criterion with mathlib's `Nat.Perfect`. -/

namespace BBRank.OddPerfect43

open Finset
open BBRank.OddPerfect (properSum Perfect perfect_iff_natPerfect)

theorem deduction_eq_sum (n d : ℕ) :
    deduction n d = ∑ i ∈ range d, if i + 2 ∣ n then i + 2 else 0 := by
  induction d with
  | zero => simp [deduction]
  | succ d ih => simp [deduction, sum_range_succ, ih]

/-- Add back the omitted divisor one; the remaining sum is the proper-divisor sum plus `n` itself. -/
theorem deduction_balance (n : ℕ) (hn : 0 < n) :
    deduction n n + 1 = properSum n + n := by
  let f : ℕ → ℕ := fun i => if i ∣ n then i else 0
  have hsplit := sum_range_add f 2 n
  have hsmall : ∑ i ∈ range 2, f i = 1 := by simp [sum_range_succ, f]
  have hshift : (∑ i ∈ range n, f (2 + i)) = deduction n n := by
    simp only [deduction_eq_sum, f, Nat.add_comm 2]
  have hbig : (∑ i ∈ range (n + 2), f i) = properSum n + n := by
    have hnd : ¬ n + 1 ∣ n := Nat.not_dvd_of_pos_of_lt hn (by omega)
    simp [sum_range_succ, f, hnd, properSum, sum_filter]
  rw [Nat.add_comm 2 n, hbig, hsmall, hshift] at hsplit
  omega

/-- This criterion includes the saturated-underflow case: a zero accumulator cannot be mistaken for one. -/
theorem criterion_iff_perfect (n : ℕ) (hn : 0 < n) :
    2 * n - deduction n n = 1 ↔ Nat.Perfect n := by
  rw [← perfect_iff_natPerfect hn]
  unfold Perfect
  have h := deduction_balance n hn
  omega

end BBRank.OddPerfect43
