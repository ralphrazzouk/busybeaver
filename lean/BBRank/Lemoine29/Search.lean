import BBRank.Lemoine29.Boot
import BBRank.Lemoine31.Statement

/-! Search completeness for one odd `n`: from the pair `(2i + 1, q)` the machine either reaches the NEXT exit of the first pair with both entries prime, or halts when the pairs run out. -/

namespace BBRank.Lemoine29

open Turing Multi
open M29 (machine)
open BBRank.Lemoine (Good Found not_found_zero found_succ good_iff_found)

/-- One failed pair: whichever of `p = 2i + 3` and `q` is composite, the machine moves to `(2i + 1, q + 1)`. -/
theorem advance (i q : ℕ) (hq : 1 ≤ q) (hno : ¬ (Nat.Prime (2 * i + 3) ∧ Nat.Prime q)) :
    Goes (PCfg (2 * i + 3) q) (PCfg (2 * i + 1) (q + 1)) := by
  by_cases hp : Nat.Prime (2 * i + 3)
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hqc : ¬ Nat.Prime (q' + 1) := fun h => hno ⟨hp, h⟩
    refine (p_prime (2 * i + 3) q' hp).trans machine ?_
    rw [show 2 * i + 3 = 2 * i + 1 + 2 by omega]
    exact q_comp (2 * i + 1) q' hqc
  · rw [show 2 * i + 3 = 2 * i + 1 + 2 by omega] at hp ⊢
    exact p_comp (2 * i + 1) q hp

/-- A pair with both entries prime exists from `(2i + 1, q)` on: the copy exit for `n` is reached. -/
theorem search_found (i : ℕ) : ∀ q, 1 ≤ q → Found i q →
    Goes (PCfg (2 * i + 1) q) (endCfg (2 * (i + q - 1) + 1)) := by
  induction i with
  | zero =>
    intro q _ hf
    exact absurd hf (not_found_zero q)
  | succ i ih =>
    intro q hq hf
    rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega]
    by_cases hboth : Nat.Prime (2 * i + 3) ∧ Nat.Prime q
    · obtain ⟨hp, hqp⟩ := hboth
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      refine (p_prime (2 * i + 3) q' hp).trans machine ?_
      have h := q_prime (2 * i + 3) q' hqp
      rwa [show 2 * i + 3 + 2 * q' = 2 * (i + 1 + (q' + 1) - 1) + 1 by omega] at h
    · have hf' : Found i (q + 1) := ((found_succ i q).mp hf).resolve_left hboth
      refine (advance i q hq hboth).trans machine ?_
      have h := ih (q + 1) (by omega) hf'
      rwa [show 2 * (i + (q + 1) - 1) + 1 = 2 * (i + 1 + q - 1) + 1 by omega] at h

theorem halts_of_goes {c H : Multi.Cfg 29 2} (h : Goes c H) (hs : Multi.step machine H = none) :
    ∃ m, steps machine m (some c) = none := by
  obtain ⟨k, hk⟩ := h
  refine ⟨1 + k, ?_⟩
  rw [steps_add, hk, steps_succ, steps_zero, Option.some_bind, hs]

/-- No pair from `(2i + 1, q)` on has both entries prime: the machine halts. -/
theorem search_fail (i : ℕ) : ∀ q, 1 ≤ q → ¬ Found i q →
    ∃ m, steps machine m (some (PCfg (2 * i + 1) q)) = none := by
  induction i with
  | zero =>
    intro q _ _
    exact halts_of_goes (p_one_halt q) (haltP_step q)
  | succ i ih =>
    intro q hq hf
    rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega]
    have hno : ¬ (Nat.Prime (2 * i + 3) ∧ Nat.Prime q) := fun h => hf ((found_succ i q).mpr (Or.inl h))
    have hf' : ¬ Found i (q + 1) := fun h => hf ((found_succ i q).mpr (Or.inr h))
    obtain ⟨k, hk⟩ := advance i q hq hno
    obtain ⟨m, hm⟩ := ih (q + 1) (by omega) hf'
    exact ⟨m + k, by rw [steps_add, hk, hm]⟩

/-- Entry of the round for `n = 2i + 5`: the pair `(2i + 1, 2)`. -/
def roundCfg (i : ℕ) : Multi.Cfg 29 2 := PCfg (2 * i + 1) 2

/-- Distinct endpoint states ensure at least one actual transition, independently of any runtime estimates. -/
theorem goes_positive {c c' : Multi.Cfg 29 2} (h : Goes c c') (hne : c.q ≠ c'.q) :
    ∃ m, 1 ≤ m ∧ steps machine m (some c) = some c' := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => exact False.elim (hne (congrArg Multi.Cfg.q (Option.some.inj hm)))
  | succ m => exact ⟨m + 1, by omega, hm⟩

/-- A representable `n` reaches exactly the next round, with positive machine progress. -/
theorem round_good (i : ℕ) (hg : Good i) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (roundCfg i)) = some (roundCfg (i + 1)) := by
  have h1 := search_found i 2 (by omega) ((good_iff_found i).mp hg)
  rw [show 2 * (i + 2 - 1) + 1 = 2 * (i + 1) + 1 by omega] at h1
  obtain ⟨m, hm1, hm⟩ := goes_positive h1 (by change G0 ≠ CL; decide)
  obtain ⟨k, hk⟩ := end_next (2 * (i + 1) + 1)
  exact ⟨k + m, by omega, by unfold roundCfg; rw [steps_add, hm, hk]⟩

/-- An `n` with no representation halts. -/
theorem round_bad (i : ℕ) (hg : ¬ Good i) : ∃ m, steps machine m (some (roundCfg i)) = none :=
  search_fail i 2 (by omega) (fun hf => hg ((good_iff_found i).mpr hf))

end BBRank.Lemoine29
