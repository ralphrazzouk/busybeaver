import BBRank.OddPerfect34.Loop
import BBRank.OddPerfect.Program

/-! The exact finite divisor range and its relation to mathlib's perfect numbers. -/

namespace BBRank.OddPerfect34
open Finset
open BBRank.OddPerfect (properSum Perfect perfect_iff_natPerfect)

theorem cost_eq_sum (n d r : ℕ) :
    cost n d r = ∑ i ∈ range r, if d + i + 2 ∣ n then d + i + 2 else 0 := by
  induction r generalizing d with
  | zero => simp [cost]
  | succ r ih =>
    simp [cost, sum_range_succ', ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- For n>=3, every proper divisor except one lies in the tested range 2..n-2. -/
theorem cost_balance (r : ℕ) : cost (r + 3) 0 r + 1 = properSum (r + 3) := by
  let f : ℕ → ℕ := fun i => if i ∣ r + 3 then i else 0
  have hsplit := sum_range_add f 2 r
  have hsmall : ∑ i ∈ range 2, f i = 1 := by simp [sum_range_succ, f]
  have hshift : (∑ i ∈ range r, f (2 + i)) = cost (r + 3) 0 r := by
    simp only [cost_eq_sum, f, Nat.zero_add, Nat.add_comm 2]
  have hnd : ¬ r + 2 ∣ r + 3 := by
    intro h
    have hd := Nat.dvd_sub (by omega : r + 2 ≤ r + 3) h (dvd_refl (r + 2))
    simp at hd
  have hbig : (∑ i ∈ range (r + 2), f i) = properSum (r + 3) := by
    unfold properSum
    rw [sum_filter]
    change (∑ i ∈ range (r + 2), f i) = ∑ i ∈ range ((r + 2) + 1), f i
    rw [sum_range_succ f (r + 2)]
    simp only [f, if_neg hnd, Nat.add_zero]
  rw [Nat.add_comm 2 r, hbig, hsmall, hshift] at hsplit
  omega

/-- Saturation cannot turn an abundant candidate into residual one. -/
theorem criterion_iff_perfect (r : ℕ) :
    r + 3 - cost (r + 3) 0 r = 1 ↔ Nat.Perfect (r + 3) := by
  rw [← perfect_iff_natPerfect (by omega : 0 < r + 3)]
  unfold Perfect
  have h := cost_balance r
  omega

/-- The synthetic boot skips only the harmless odd inputs one and three. -/
theorem small_odd_not_perfect (n : ℕ) (hn : Odd n) (hsmall : n < 5) : ¬ Nat.Perfect n := by
  obtain ⟨k, hk⟩ := hn
  have h : n = 1 ∨ n = 3 := by omega
  rcases h with rfl | rfl
  · rw [← perfect_iff_natPerfect (by decide : 0 < 1)]
    change ¬ properSum 1 = 1
    decide
  · intro hp
    have hh := (criterion_iff_perfect 0).mpr hp
    norm_num [cost] at hh

end BBRank.OddPerfect34
