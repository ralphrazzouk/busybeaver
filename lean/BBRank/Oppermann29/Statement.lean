import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

/-! # Oppermann's conjecture

For every `n ≥ 2` there is a prime strictly between `n² − n` and `n²` and a prime strictly between `n²` and `n² + n` (Oppermann 1882). The two half-intervals of every `n` are the open intervals between consecutive quarter-squares `⌊k²/4⌋`, which is how the machine walks them. -/

namespace BBRank.Oppermann

def OppermannConjecture : Prop := ∀ n : ℕ, 2 ≤ n →
  (∃ p, p.Prime ∧ n * n - n < p ∧ p < n * n) ∧ (∃ p, p.Prime ∧ n * n < p ∧ p < n * n + n)

/-- The quarter-square `⌊k²/4⌋`: `j²` for `k = 2j` and `j(j+1)` for `k = 2j + 1`. -/
def qs (k : ℕ) : ℕ := k * k / 4

theorem qs_even (j : ℕ) : qs (2 * j) = j * j := by
  unfold qs
  rw [show 2 * j * (2 * j) = 4 * (j * j) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem qs_odd (j : ℕ) : qs (2 * j + 1) = j * (j + 1) := by
  unfold qs
  rw [show (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 by ring]
  omega

theorem qs_succ (k : ℕ) (hk : 1 ≤ k) : qs k + (k - 1) / 2 + 1 = qs (k + 1) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  · rw [qs_even, qs_odd]
    have : j * (j + 1) = j * j + j := by ring
    omega
  · rw [qs_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, qs_even]
    have : (j + 1) * (j + 1) = j * (j + 1) + j + 1 := by ring
    omega

theorem qs_pos (k : ℕ) (hk : 4 ≤ k) : 1 ≤ qs k := by
  unfold qs
  have : 16 ≤ k * k := by nlinarith
  omega

theorem not_prime_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ Nat.Prime (a * b) := by
  intro hp
  have hd : a ∣ a * b := dvd_mul_right a b
  have he := (hp.dvd_iff_eq (by omega : a ≠ 1)).mp hd
  nlinarith

/-- Every quarter-square from `k = 4` on is a square or a pronic number with both factors at least two. -/
theorem qs_not_prime (k : ℕ) (hk : 4 ≤ k) : ¬ Nat.Prime (qs k) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  · rw [qs_even]; exact not_prime_mul_of_two_le j j (by omega) (by omega)
  · rw [qs_odd]; exact not_prime_mul_of_two_le j (j + 1) (by omega) (by omega)

/-- A prime strictly inside the quarter-square interval `k`. -/
def Good (k : ℕ) : Prop := ∃ p : ℕ, Nat.Prime p ∧ qs k < p ∧ p < qs (k + 1)

theorem good_iff_left (j : ℕ) :
    Good (2 * j + 1) ↔ ∃ p, p.Prime ∧ (j + 1) * (j + 1) - (j + 1) < p ∧ p < (j + 1) * (j + 1) := by
  unfold Good
  rw [qs_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, qs_even]
  have h1 : (j + 1) * (j + 1) - (j + 1) = j * (j + 1) := by
    have : (j + 1) * (j + 1) = j * (j + 1) + (j + 1) := by ring
    omega
  rw [h1]

theorem good_iff_right (j : ℕ) :
    Good (2 * j) ↔ ∃ p, p.Prime ∧ j * j < p ∧ p < j * j + j := by
  unfold Good
  rw [qs_even, qs_odd]
  have : j * (j + 1) = j * j + j := by ring
  rw [this]

theorem conjecture_iff_good : OppermannConjecture ↔ ∀ k, 3 ≤ k → Good k := by
  constructor
  · intro hc k hk
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · exact (good_iff_right j).mpr (hc j (by omega)).2
    · exact (good_iff_left j).mpr (hc (j + 1) (by omega)).1
  · intro hg n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact ⟨(good_iff_left j).mp (hg _ (by omega)),
      (good_iff_right (j + 1)).mp (hg (2 * (j + 1)) (by omega))⟩

/-- The interval `(2, 4)` contains `3`; the machine's boot passes it by finding `2` instead, which is why the proof starts at `k = 4`. -/
theorem good_three : Good 3 := ⟨3, by decide, by decide, by decide⟩

theorem conjecture_iff_good_from_four : OppermannConjecture ↔ ∀ k, 4 ≤ k → Good k := by
  rw [conjecture_iff_good]
  constructor
  · intro h k hk; exact h k (by omega)
  · intro h k hk
    rcases Nat.lt_or_ge k 4 with hlt | hge
    · have : k = 3 := by omega
      subst this; exact good_three
    · exact h k hge

end BBRank.Oppermann
