import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

/-! # Lemoine's conjecture

Every odd `n > 5` is `p + 2q` with `p` and `q` prime (Lemoine 1895; Levy's conjecture). The machine walks `n = 2i + 5` for `i = 1, 2, …` and, for each, the pairs `(2(i−t)+1, 2+t)` for `t = 0, …, i`. -/

namespace BBRank.Lemoine

def LemoineConjecture : Prop :=
  ∀ n : ℕ, 5 < n → Odd n → ∃ p q, p.Prime ∧ q.Prime ∧ p + 2 * q = n

/-- Round `i` searches `n = 2i + 5`. -/
def Good (i : ℕ) : Prop := ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + 2 * q = 2 * i + 5

/-- From the pair `(2i + 1, q)` on, some pair `(2(i−t)+1, q+t)` with `t ≤ i` has both entries prime. -/
def Found (i q : ℕ) : Prop := ∃ t, t ≤ i ∧ Nat.Prime (2 * (i - t) + 1) ∧ Nat.Prime (q + t)

theorem not_found_zero (q : ℕ) : ¬ Found 0 q := by
  rintro ⟨t, ht, hp, _⟩
  have : t = 0 := by omega
  subst this
  exact Nat.not_prime_one hp

theorem found_succ (i q : ℕ) :
    Found (i + 1) q ↔ (Nat.Prime (2 * i + 3) ∧ Nat.Prime q) ∨ Found i (q + 1) := by
  constructor
  · rintro ⟨t, ht, hp, hq⟩
    cases t with
    | zero =>
      left
      rw [show 2 * (i + 1 - 0) + 1 = 2 * i + 3 by omega] at hp
      exact ⟨hp, by simpa using hq⟩
    | succ t =>
      right
      refine ⟨t, by omega, ?_, ?_⟩
      · rwa [show 2 * (i - t) + 1 = 2 * (i + 1 - (t + 1)) + 1 by omega]
      · rwa [show q + 1 + t = q + (t + 1) by omega]
  · rintro (⟨hp, hq⟩ | ⟨t, ht, hp, hq⟩)
    · exact ⟨0, by omega, by rwa [show 2 * (i + 1 - 0) + 1 = 2 * i + 3 by omega], by simpa using hq⟩
    · refine ⟨t + 1, by omega, ?_, ?_⟩
      · rwa [show 2 * (i + 1 - (t + 1)) + 1 = 2 * (i - t) + 1 by omega]
      · rwa [show q + (t + 1) = q + 1 + t by omega]

theorem good_iff_found (i : ℕ) : Good i ↔ Found i 2 := by
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    have hq2 := hq.two_le
    have hp2 := hp.two_le
    refine ⟨q - 2, by omega, ?_, ?_⟩
    · rwa [show 2 * (i - (q - 2)) + 1 = p by omega]
    · rwa [show 2 + (q - 2) = q by omega]
  · rintro ⟨t, ht, hp, hq⟩
    exact ⟨2 * (i - t) + 1, 2 + t, hp, hq, by omega⟩

theorem conjecture_iff_good : LemoineConjecture ↔ ∀ i, 1 ≤ i → Good i := by
  constructor
  · intro hc i hi
    exact hc (2 * i + 5) (by omega) ⟨i + 2, by ring⟩
  · intro hg n hn hodd
    obtain ⟨m, rfl⟩ := hodd
    obtain ⟨p, q, hp, hq, he⟩ := hg (m - 2) (by omega)
    exact ⟨p, q, hp, hq, by omega⟩

end BBRank.Lemoine
