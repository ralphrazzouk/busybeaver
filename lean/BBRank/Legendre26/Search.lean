import BBRank.Legendre26.Boot
import BBRank.Legendre.Program

/-! Search completeness between consecutive squares, including the deliberately tested composite lower square. Every candidate the steady-state run tests is at least `4`, so the `3 ≤ m` side conditions of `prime_run` / `composite_run` are always met; the proof covers the intervals `n ≥ 2` (the boot lands on `n = 2`) and `n = 1` is checked directly. -/

namespace BBRank.Legendre26

open Turing Multi
open M26 (machine)

theorem find_prime (a : ℕ) : ∀ B m, 3 ≤ m →
    (∃ p, m ≤ p ∧ p ≤ m + a ∧ Nat.Prime p) →
    ∃ p r, m ≤ p ∧ p + r = m + a ∧ Nat.Prime p ∧
      Goes (candCfg B m a) (primeCfg p (ones B) (ones r)) := by
  induction a with
  | zero =>
    intro B m hm ⟨p, hmp, hpm, hp⟩
    have he : p = m := by omega
    subst p
    exact ⟨m, 0, le_rfl, rfl, hp, prime_run m (ones B) [] hm hp⟩
  | succ a ih =>
    intro B m hm ⟨p, hmp, hpm, hp⟩
    by_cases hprime : Nat.Prime m
    · exact ⟨m, a + 1, le_rfl, rfl, hprime, prime_run m (ones B) (ones (a + 1)) hm hprime⟩
    · have hne : p ≠ m := fun he => hprime (he ▸ hp)
      obtain ⟨q, r, hmq, hqr, hq, hr⟩ := ih B (m + 1) (by omega) ⟨p, by omega, by omega, hp⟩
      exact ⟨q, r, by omega, by omega, hq, (composite_next B m a hm hprime).trans machine hr⟩

/-- If every candidate in a suffix is composite, reach the actual halt row with the suffix exhausted. -/
theorem scan_composites (a : ℕ) : ∀ B m, 3 ≤ m →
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

theorem square_not_prime (n : ℕ) : ¬ Nat.Prime (n * n) := by
  intro hp
  rcases n with _ | _ | n
  · exact Nat.not_prime_zero hp
  · exact Nat.not_prime_one hp
  · have hd : n + 2 ∣ (n + 2) * (n + 2) := ⟨n + 2, rfl⟩
    have he := (hp.dvd_iff_eq (by omega : n + 2 ≠ 1)).mp hd
    nlinarith

/-- Entry for interval `n`: the lower square is included as a harmless composite candidate. -/
def intervalCfg (n : ℕ) : Multi.Cfg 26 2 := candCfg (n + 1) (n * n) (2 * n)

def Good (n : ℕ) : Prop := ∃ p : ℕ, Nat.Prime p ∧ n * n < p ∧ p < (n + 1) * (n + 1)

theorem conjecture_iff_good : BBRank.Legendre.LegendreConjecture ↔ ∀ n, 1 ≤ n → Good n := Iff.rfl

/-- The interval `(1, 4)` contains `2`; the machine's boot skips it (it tests only `3` before joining the run at `n = 2`), which is why the interval induction starts at `n = 2`. -/
theorem good_one : Good 1 := ⟨2, by decide, by decide, by decide⟩

theorem conjecture_iff_good_from_two : BBRank.Legendre.LegendreConjecture ↔ ∀ n, 2 ≤ n → Good n := by
  rw [conjecture_iff_good]
  constructor
  · intro h n hn; exact h n (by omega)
  · intro h n hn
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have : n = 1 := by omega
      subst this; exact good_one
    · exact h n hge

/-- Distinct endpoint states ensure at least one actual transition, independently of any runtime estimates. -/
theorem goes_positive {c c' : Multi.Cfg 26 2} (h : Goes c c') (hne : c.q ≠ c'.q) :
    ∃ m, 1 ≤ m ∧ steps machine m (some c) = some c' := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => exact False.elim (hne (congrArg Multi.Cfg.q (Option.some.inj hm)))
  | succ m => exact ⟨m + 1, by omega, hm⟩

/-- A successful interval reaches exactly the next interval, with positive machine progress. -/
theorem interval_good (n : ℕ) (hn : 2 ≤ n) (hg : Good n) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (intervalCfg n)) = some (intervalCfg (n + 1)) := by
  obtain ⟨p, hp, hlo, hhi⟩ := hg
  obtain ⟨q, r, _, hqr, _, hr⟩ := find_prime (2 * n) (n + 1) (n * n) (by nlinarith)
    ⟨p, by omega, by nlinarith, hp⟩
  obtain ⟨m, hmpos, hm⟩ := goes_positive hr (by change (1 : State) ≠ 24; decide)
  obtain ⟨k, hk⟩ := prime_advance (n + 1) q r
  refine ⟨k + m, by omega, ?_⟩
  unfold intervalCfg
  rw [steps_add, hm, hk]
  have he : q + r + 1 = (n + 1) * (n + 1) := by nlinarith
  rw [he]

/-- An interval without a prime halts on its final composite candidate. -/
theorem interval_bad (n : ℕ) (hn : 2 ≤ n) (hg : ¬ Good n) :
    ∃ m, steps machine m (some (intervalCfg n)) = none := by
  have hp : ∀ p, n * n ≤ p → p ≤ n * n + 2 * n → ¬ Nat.Prime p := by
    intro p hlo hhi hprime
    by_cases he : p = n * n
    · exact square_not_prime n (he ▸ hprime)
    · exact hg ⟨p, hprime, by omega, by nlinarith⟩
  obtain ⟨m, hm⟩ := scan_composites (2 * n) (n + 1) (n * n) (by nlinarith) hp
  have hs := (composite_halt (n + 1) (n * n + 2 * n) (by nlinarith)
    (hp _ (by omega) le_rfl)).2
  refine ⟨1 + m, ?_⟩
  unfold intervalCfg
  rw [steps_add, hm, steps_succ, steps_zero, Option.some_bind, hs]

end BBRank.Legendre26
