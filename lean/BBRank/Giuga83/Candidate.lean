import BBRank.Giuga83.Divisor

/-! Descending divisor enumeration and the exact candidate predicate, independent of power-sum arithmetic. -/
namespace BBRank.Giuga83
open Turing Multi
open M83 (machine)

/-- Kept local so machine verification does not depend on the independent power-sum proof. -/
def MachineCriterion (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1)

def AllPass (n d : ℕ) : Prop := ∀ p : ℕ, 2 ≤ p → p ≤ d → Pass n p

theorem scan_accept (d : ℕ) : ∀ n, AllPass (n + 1) (d + 1) →
    ∃ m, steps machine m (some (divCfg (n + 1) (d + 1))) = none := by
  induction d with
  | zero => intro n _; exact divisor_one n
  | succ d ih =>
    intro n hg
    have hp := hg (d + 2) (by omega) (by omega)
    have hr := divisor_step n d
    rw [if_pos hp] at hr
    obtain ⟨k, hk⟩ := hr
    obtain ⟨m, hm⟩ := ih n (fun p hp hpd => hg p hp (by omega))
    exact ⟨m + k, by rw [steps_add, hk, hm]⟩

theorem scan_reject (d : ℕ) : ∀ n, ¬ AllPass (n + 1) (d + 1) →
    Goes (divCfg (n + 1) (d + 1)) (rejectCfg (n + 1)) := by
  induction d with
  | zero =>
    intro n hg
    exact False.elim (hg (fun p hp hpd => False.elim (by omega)))
  | succ d ih =>
    intro n hg
    have hr := divisor_step n d
    by_cases hp : Pass (n + 1) (d + 2)
    · rw [if_pos hp] at hr
      refine hr.trans machine (ih n ?_)
      intro hprev
      apply hg
      intro p hp2 hpd
      by_cases he : p = d + 2
      · simpa only [he] using hp
      · exact hprev p hp2 (by omega)
    · rwa [if_neg hp] at hr

/-- Starting at d=n enforces compositeness: q=1 cannot pass the prime candidate itself. -/
theorem allPass_iff (n : ℕ) (hn : 2 ≤ n) :
    AllPass n n ↔ ¬ Nat.Prime n ∧ MachineCriterion n := by
  constructor
  · intro h
    constructor
    · intro hp
      have hg := h n hn le_rfl hp (dvd_refl n)
      have hq := hg.1
      rw [Nat.div_self (by omega)] at hq
      omega
    · intro p hp hpn
      exact (h p hp.two_le (Nat.le_of_dvd (by omega) hpn) hp hpn).2
  · rintro ⟨hnp, hc⟩ p _ _ hp hpn
    refine ⟨?_, hc p hp hpn⟩
    have he := Nat.div_mul_cancel hpn
    by_contra hq
    have hqle : n / p ≤ 1 := Nat.le_of_not_gt hq
    rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
    · rw [h0, Nat.zero_mul] at he
      omega
    · have h1 : n / p = 1 := Nat.le_antisymm hqle hpos
      rw [h1, Nat.one_mul] at he
      exact hnp (he ▸ hp)

theorem candidate_accept (n : ℕ) (hn : 2 ≤ n) (h : ¬ Nat.Prime n ∧ MachineCriterion n) :
    ∃ m, steps machine m (some (divCfg n n)) = none := by
  have he : n - 1 + 1 = n := by omega
  have hr := scan_accept (n - 1) (n - 1)
  rw [he] at hr
  exact hr ((allPass_iff n hn).mpr h)

theorem candidate_reject (n : ℕ) (hn : 2 ≤ n) (h : ¬ (¬ Nat.Prime n ∧ MachineCriterion n)) :
    Goes (divCfg n n) (rejectCfg n) := by
  have he : n - 1 + 1 = n := by omega
  have hr := scan_reject (n - 1) (n - 1)
  rw [he] at hr
  exact hr (fun hg => h ((allPass_iff n hn).mp hg))

theorem goes_positive {c c' : Multi.Cfg 83 2} (h : Goes c c') (hne : c.q ≠ c'.q) :
    ∃ m, 1 ≤ m ∧ steps machine m (some c) = some c' := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => exact False.elim (hne (congrArg Multi.Cfg.q (Option.some.inj hm)))
  | succ m => exact ⟨m + 1, by omega, hm⟩

/-- Distinct DIV and NEW_N states give positive progress without a runtime estimate. -/
theorem candidate_next (n : ℕ) (hn : 2 ≤ n) (h : ¬ (¬ Nat.Prime n ∧ MachineCriterion n)) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (divCfg n n)) = some (divCfg (n + 1) (n + 1)) := by
  obtain ⟨m, hmpos, hm⟩ := goes_positive (candidate_reject n hn h) (by change (10 : State) ≠ 1; decide)
  have he : n - 1 + 1 = n := by omega
  have hr := reject_next (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, he] at hr
  obtain ⟨k, hk⟩ := hr
  exact ⟨k + m, by omega, by rw [steps_add, hm, hk]⟩

end BBRank.Giuga83
