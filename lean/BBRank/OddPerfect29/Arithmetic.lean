import BBRank.OddPerfect29.Loop
import BBRank.OddPerfect.Program

/-! Odd-only arithmetic: every proper divisor of an odd candidate is among the visited odd divisors, including one. -/

namespace BBRank.OddPerfect29
open Finset
open BBRank.OddPerfect (properSum Perfect perfect_iff_natPerfect)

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

/-- Initial budget is the physical span n+1, not the represented odd integer n. -/
theorem criterion_iff_perfect (r : ℕ) :
    2 * (r + 1) - cost (2 * r + 1) 0 r = 1 ↔ Nat.Perfect (2 * r + 1) := by
  rw [cost_eq_properSum, ← perfect_iff_natPerfect (by omega : 0 < 2 * r + 1)]
  unfold Perfect
  omega

theorem not_perfect_one : ¬ Nat.Perfect 1 := by
  intro hp
  have h := (criterion_iff_perfect 0).mpr hp
  norm_num [cost] at h

end BBRank.OddPerfect29
