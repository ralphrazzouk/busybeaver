import BBRank.Quasiperfect30.Loop
import BBRank.OddPerfect.Program

/-! Odd-only arithmetic: every proper divisor of an odd candidate is among the visited odd divisors, including one. With capacity `n + 2` the residual is one exactly when the proper divisors sum to `n + 1`. -/

namespace BBRank.Quasiperfect30
open Finset
open BBRank.OddPerfect (properSum)

/-- `n` is quasiperfect: the sum of all its divisors is `2n + 1`. -/
def Quasiperfect (n : ℕ) : Prop := ∑ i ∈ n.divisors, i = 2 * n + 1

theorem quasiperfect_iff_proper (n : ℕ) : Quasiperfect n ↔ ∑ i ∈ n.properDivisors, i = n + 1 := by
  unfold Quasiperfect
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

def term (n i : ℕ) : ℕ := if i ∣ n then i else 0

theorem cost_eq_sum (n k r : ℕ) :
    cost n k r = ∑ i ∈ range r, term n (2 * (k + i) + 1) := by
  induction r generalizing k with
  | zero => simp [cost]
  | succ r ih => simp [cost, term, sum_range_succ', ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem even_not_dvd_odd (n k : ℕ) (hn : Odd n) : ¬ 2 * k ∣ n := by
  rintro ⟨c, hc⟩
  have he : n = 2 * (k * c) := by rw [hc]; ring
  obtain ⟨j, hj⟩ := hn
  omega

/-- Pair the full range into even zero contributions and odd contributions. -/
theorem paired_sum (r n : ℕ) (hn : Odd n) :
    (∑ i ∈ range (2 * r + 1), term n i) = ∑ i ∈ range r, term n (2 * i + 1) := by
  induction r with
  | zero => simp [term]
  | succ r ih =>
    have he : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    have hz : term n (2 * r + 1 + 1) = 0 := by
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
      exact if_neg (even_not_dvd_odd n (r + 1) hn)
    rw [he, sum_range_succ (term n) (2 * r + 1 + 1), sum_range_succ (term n) (2 * r + 1),
      ih, sum_range_succ (fun i => term n (2 * i + 1)) r, hz, Nat.add_zero]

theorem cost_eq_properSum (r : ℕ) : cost (2 * r + 1) 0 r = properSum (2 * r + 1) := by
  unfold properSum
  rw [sum_filter]
  change cost (2 * r + 1) 0 r = ∑ i ∈ range (2 * r + 1), term (2 * r + 1) i
  rw [paired_sum r (2 * r + 1) ⟨r, rfl⟩, cost_eq_sum]
  simp only [Nat.zero_add]

theorem properSum_eq (n : ℕ) (hn : 0 < n) : properSum n = ∑ i ∈ n.properDivisors, i := by
  unfold properSum
  rw [Nat.filter_dvd_eq_properDivisors (Nat.ne_of_gt hn)]

/-- The initial budget is the capacity `n + 2`, one more than the physical span `n + 1`. -/
theorem criterion_iff_quasiperfect (r : ℕ) :
    2 * (r + 1) + 1 - cost (2 * r + 1) 0 r = 1 ↔ Quasiperfect (2 * r + 1) := by
  rw [cost_eq_properSum, properSum_eq _ (by omega), quasiperfect_iff_proper]
  omega

theorem not_quasiperfect_one : ¬ Quasiperfect 1 := by
  rw [quasiperfect_iff_proper]
  simp

end BBRank.Quasiperfect30
