import BBRank.Oppermann28.Boot
import BBRank.Oppermann29.Statement

/-! Search completeness between consecutive quarter-squares, including the deliberately tested composite left end. The quarter-square arithmetic is shared with the 29-state development (`BBRank.Oppermann29.Statement`). Every candidate from interval `k = 4` on is at least four, which is what the merged 28-state gadget needs. -/

namespace BBRank.Oppermann28

open Turing Multi
open M28 (machine)
open BBRank.Oppermann (qs qs_succ qs_pos qs_not_prime Good)

/-- The left end of interval `k ≥ 4` is at least four, so no candidate ever falls into the merged-away or boot rows of the gadget. -/
theorem qs_four_le (k : ℕ) (hk : 4 ≤ k) : 4 ≤ qs k := by
  unfold qs
  have : 16 ≤ k * k := by nlinarith
  omega

theorem find_prime (a : ℕ) : ∀ B m, 3 ≤ m →
    (∃ p, m ≤ p ∧ p ≤ m + a ∧ Nat.Prime p) →
    ∃ p r, m ≤ p ∧ p + r = m + a ∧ Nat.Prime p ∧
      Goes (candCfg B m a) (primeCfg p (ones B) (ones r)) := by
  induction a with
  | zero =>
    intro B m _ ⟨p, hmp, hpm, hp⟩
    have he : p = m := by omega
    subst p
    exact ⟨m, 0, le_rfl, rfl, hp, prime_run m (ones B) [] (by omega) hp⟩
  | succ a ih =>
    intro B m hm ⟨p, hmp, hpm, hp⟩
    by_cases hprime : Nat.Prime m
    · exact ⟨m, a + 1, le_rfl, rfl, hprime, prime_run m (ones B) (ones (a + 1)) hm hprime⟩
    · have hne : p ≠ m := fun he => hprime (he ▸ hp)
      obtain ⟨q, r, hmq, hqr, hq, hr⟩ := ih B (m + 1) (by omega) ⟨p, by omega, by omega, hp⟩
      exact ⟨q, r, by omega, by omega, hq, (composite_next B m a (by omega) hprime).trans machine hr⟩

/-- If every candidate in a suffix is composite, reach the actual halt row with the suffix exhausted. -/
theorem scan_composites (a : ℕ) : ∀ B m, 2 ≤ m →
    (∀ p, m ≤ p → p ≤ m + a → ¬ Nat.Prime p) →
    Goes (candCfg B m a) (compCfg (m + a) (ones B) []) := by
  induction a with
  | zero =>
    intro B m hm hp
    simpa using (composite_halt B m hm (hp m le_rfl (by omega))).1
  | succ a ih =>
    intro B m hm hp
    have h1 := composite_next B m a hm (hp m le_rfl (by omega))
    have h2 := ih B (m + 1) (by omega) (fun p h1 h2 => hp p (by omega) (by omega))
    have h := h1.trans machine h2
    simpa only [Nat.add_assoc, Nat.add_comm 1 a] using h

/-- Entry for interval `k`: `L = k`, the left end `⌊k²/4⌋` as a harmless composite candidate, and `⌊(k−1)/2⌋` further candidates up to the right end. -/
def intervalCfg (k : ℕ) : Multi.Cfg 28 2 := candCfg k (qs k) ((k - 1) / 2)

/-- Distinct endpoint states ensure at least one actual transition, independently of any runtime estimates. -/
theorem goes_positive {c c' : Multi.Cfg 28 2} (h : Goes c c') (hne : c.q ≠ c'.q) :
    ∃ m, 1 ≤ m ∧ steps machine m (some c) = some c' := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => exact False.elim (hne (congrArg Multi.Cfg.q (Option.some.inj hm)))
  | succ m => exact ⟨m + 1, by omega, hm⟩

/-- A successful interval reaches exactly the next interval, with positive machine progress. -/
theorem interval_good (k : ℕ) (hk : 4 ≤ k) (hg : Good k) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (intervalCfg k)) = some (intervalCfg (k + 1)) := by
  obtain ⟨p, hp, hlo, hhi⟩ := hg
  have hq := qs_succ k (by omega)
  obtain ⟨q, r, _, hqr, _, hr⟩ := find_prime ((k - 1) / 2) k (qs k) (by have := qs_four_le k hk; omega)
    ⟨p, by omega, by omega, hp⟩
  obtain ⟨m, hmpos, hm⟩ := goes_positive hr (by change G0 ≠ H8; decide)
  obtain ⟨j, hj⟩ := prime_advance k q r
  refine ⟨j + m, by omega, ?_⟩
  unfold intervalCfg
  rw [steps_add, hm, hj]
  have he : q + r + 1 = qs (k + 1) := by omega
  rw [he, show k / 2 = (k + 1 - 1) / 2 by omega]

/-- An interval without a prime halts on its final composite candidate. -/
theorem interval_bad (k : ℕ) (hk : 4 ≤ k) (hg : ¬ Good k) :
    ∃ m, steps machine m (some (intervalCfg k)) = none := by
  have hq := qs_succ k (by omega)
  have hp : ∀ p, qs k ≤ p → p ≤ qs k + (k - 1) / 2 → ¬ Nat.Prime p := by
    intro p hlo hhi hprime
    by_cases he : p = qs k
    · exact qs_not_prime k hk (he ▸ hprime)
    · exact hg ⟨p, hprime, by omega, by omega⟩
  obtain ⟨m, hm⟩ := scan_composites ((k - 1) / 2) k (qs k) (by have := qs_four_le k hk; omega) hp
  have hs := (composite_halt k (qs k + (k - 1) / 2) (by have := qs_four_le k hk; omega)
    (hp _ (by omega) le_rfl)).2
  refine ⟨1 + m, ?_⟩
  unfold intervalCfg
  rw [steps_add, hm, steps_succ, steps_zero, Option.some_bind, hs]

end BBRank.Oppermann28
