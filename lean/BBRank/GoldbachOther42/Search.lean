import BBRank.GoldbachOther42.Count

/-! One candidate `n`: the machine tests `p = n - 2a²` for `a = 0, 1, …` with the tape `1^c 0 1^p 0 1^(2a²) 0 1^(2a+1)`. Each lemma is a strong induction on the remaining block `g = n - 2a²`. -/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

/-- Some `b ≥ a` leaves a prime: the next candidate is reached with the counter unchanged. -/
theorem round_good (n c : ℕ) : ∀ g a, n = 2 * a ^ 2 + g →
    (∃ b, a ≤ b ∧ 2 * b ^ 2 < n ∧ Nat.Prime (n - 2 * b ^ 2)) →
    Goes (testCfg c g (2 * a ^ 2) (2 * a + 1)) (testCfg c (n + 2) 0 1) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro a hn ⟨b, hab, hb, hpb⟩
    by_cases hp : Nat.Prime g
    · have h := prime_next c g (2 * a ^ 2) (2 * a + 1) hp
      rwa [show g + 2 * a ^ 2 + 2 = n + 2 by omega] at h
    · have hba : a < b := by
        rcases Nat.eq_or_lt_of_le hab with rfl | h
        · exact absurd (by rwa [show n - 2 * a ^ 2 = g by omega] at hpb) hp
        · exact h
      have hsq : 2 * (a + 1) ^ 2 ≤ 2 * b ^ 2 := by
        have := Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2
        omega
      have hg : g = (n - 2 * (a + 1) ^ 2) + 2 * (2 * a) + 2 := by
        have : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
        omega
      have h1 := comp_next c (n - 2 * (a + 1) ^ 2) (2 * a ^ 2) (2 * a) (by rwa [← hg])
      rw [← hg, show 2 * a ^ 2 + 2 * (2 * a) + 2 = 2 * (a + 1) ^ 2 by ring,
        show 2 * a + 3 = 2 * (a + 1) + 1 by omega] at h1
      have h2 := ih (n - 2 * (a + 1) ^ 2) (by omega) (a + 1) (by omega) ⟨b, by omega, hb, hpb⟩
      exact h1.trans machine h2

/-- Exhausting the block after the last admissible `a`: the hole reaches a one-cell block. -/
theorem round_exhaust (n c a : ℕ) (hodd : Odd n) (hn : 2 * a ^ 2 < n) (hlast : n < 2 * (a + 1) ^ 2)
    (hnp : ¬ Nat.Prime (n - 2 * a ^ 2)) :
    ∃ t s, Goes (testCfg c (n - 2 * a ^ 2) (2 * a ^ 2) (2 * a + 1))
      (holeCfg c 1 (2 * a ^ 2 + 2 * t) t s []) ∧ n + 2 = 2 * a ^ 2 + 2 * t + 3 := by
  obtain ⟨t, ht⟩ : ∃ t, n - 2 * a ^ 2 = 2 * t + 1 := by
    obtain ⟨u, hu⟩ := hodd
    exact ⟨u - a ^ 2, by omega⟩
  have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  have htk : t ≤ 2 * a := by omega
  refine ⟨t, 2 * a - t, ?_, by omega⟩
  rw [ht]
  refine (comp_start c (2 * t + 1) (2 * a ^ 2) (2 * a) (by omega) (by rwa [← ht])).trans machine ?_
  have h := hole_steps_part c (2 * a ^ 2) (2 * a - t) [] t 1 0
  rw [show 1 + 2 * t = 2 * t + 1 by omega, show t + (2 * a - t) = 2 * a by omega, Nat.zero_add] at h
  exact h

/-- No `b ≥ a` leaves a prime and fewer than two failures so far: the counter grows and the next candidate is reached. -/
theorem round_bad (n c : ℕ) (hodd : Odd n) (hc : c ≤ 1) : ∀ g a, n = 2 * a ^ 2 + g → 1 ≤ g →
    (∀ b, a ≤ b → 2 * b ^ 2 < n → ¬ Nat.Prime (n - 2 * b ^ 2)) →
    Goes (testCfg c g (2 * a ^ 2) (2 * a + 1)) (testCfg (c + 1) (n + 2) 0 1) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro a hn hg1 hno
    have hnp : ¬ Nat.Prime g := by
      have := hno a le_rfl (by omega)
      rwa [show n - 2 * a ^ 2 = g by omega] at this
    have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
    by_cases hroom : 2 * (a + 1) ^ 2 < n
    · have hg : g = (n - 2 * (a + 1) ^ 2) + 2 * (2 * a) + 2 := by omega
      have h1 := comp_next c (n - 2 * (a + 1) ^ 2) (2 * a ^ 2) (2 * a) (by rwa [← hg])
      rw [← hg, show 2 * a ^ 2 + 2 * (2 * a) + 2 = 2 * (a + 1) ^ 2 by ring,
        show 2 * a + 3 = 2 * (a + 1) + 1 by omega] at h1
      exact h1.trans machine (ih (n - 2 * (a + 1) ^ 2) (by omega) (a + 1) (by omega) (by omega)
        (fun b hb hbn => hno b (by omega) hbn))
    · have hlast : n < 2 * (a + 1) ^ 2 := by
        rcases Nat.lt_or_ge n (2 * (a + 1) ^ 2) with h | h
        · exact h
        · obtain ⟨u, hu⟩ := hodd
          omega
      obtain ⟨t, s, hrun, he⟩ := round_exhaust n c a hodd (by omega) hlast (by rwa [show n - 2 * a ^ 2 = g by omega])
      rw [show n - 2 * a ^ 2 = g by omega] at hrun
      refine hrun.trans machine ?_
      rw [he]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
      · exact exhaust_zero _ t s
      · exact exhaust_one _ t s

/-- No `b ≥ a` leaves a prime after two failures: the machine halts. -/
theorem round_halt (n : ℕ) (hodd : Odd n) : ∀ g a, n = 2 * a ^ 2 + g → 1 ≤ g →
    (∀ b, a ≤ b → 2 * b ^ 2 < n → ¬ Nat.Prime (n - 2 * b ^ 2)) →
    ∃ C, Goes (testCfg 2 g (2 * a ^ 2) (2 * a + 1)) C ∧ Multi.step machine C = none := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro a hn hg1 hno
    have hnp : ¬ Nat.Prime g := by
      have := hno a le_rfl (by omega)
      rwa [show n - 2 * a ^ 2 = g by omega] at this
    have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
    by_cases hroom : 2 * (a + 1) ^ 2 < n
    · have hg : g = (n - 2 * (a + 1) ^ 2) + 2 * (2 * a) + 2 := by omega
      have h1 := comp_next 2 (n - 2 * (a + 1) ^ 2) (2 * a ^ 2) (2 * a) (by rwa [← hg])
      rw [← hg, show 2 * a ^ 2 + 2 * (2 * a) + 2 = 2 * (a + 1) ^ 2 by ring,
        show 2 * a + 3 = 2 * (a + 1) + 1 by omega] at h1
      obtain ⟨C, hC, hstop⟩ := ih (n - 2 * (a + 1) ^ 2) (by omega) (a + 1) (by omega) (by omega)
        (fun b hb hbn => hno b (by omega) hbn)
      exact ⟨C, h1.trans machine hC, hstop⟩
    · have hlast : n < 2 * (a + 1) ^ 2 := by
        rcases Nat.lt_or_ge n (2 * (a + 1) ^ 2) with h | h
        · exact h
        · obtain ⟨u, hu⟩ := hodd
          omega
      obtain ⟨t, s, hrun, -⟩ := round_exhaust n 2 a hodd (by omega) hlast (by rwa [show n - 2 * a ^ 2 = g by omega])
      rw [show n - 2 * a ^ 2 = g by omega] at hrun
      obtain ⟨C, hC, hstop⟩ := exhaust_two (2 * a ^ 2 + 2 * t) t s
      exact ⟨C, hrun.trans machine hC, hstop⟩

end BBRank.GoldbachOther42
