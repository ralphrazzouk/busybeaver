import BBRank.Giuga82.Candidate
import BBRank.Giuga82.Boot

/-! Complete unbounded search on the frozen 82-state table. Native computation is confined to table certificates and the fixed blank boot. -/
namespace BBRank.Giuga82
open Multi
open M82 (machine)

/-- Every candidate before the first witness is entered, including every even candidate. Elapsed time grows without bound. -/
theorem reaches_candidate (i : ℕ) (hprev : ∀ j < i, ¬ (¬ Nat.Prime (j + 2) ∧ MachineCriterion (j + 2))) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 82))) = some (divCfg (i + 2) (i + 2)) := by
  induction i with
  | zero => exact ⟨29, by omega, boot_steps⟩
  | succ i ih =>
    obtain ⟨m, hm, hr⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hn⟩ := candidate_next (i + 2) (by omega) (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hr]; simpa only [Nat.add_assoc] using hn⟩

/-- Halting equivalence for the actual table, not an assumed abstract-machine contract. -/
theorem halts_iff_witness :
    Multi.Halts M82.machine (by decide : 0 < 82) ↔
      ∃ n : ℕ, 2 ≤ n ∧ ¬ Nat.Prime n ∧ MachineCriterion n := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    rw [nth_cfg_eq_steps] at hN
    by_contra h
    have hprev : ∀ j < N + 1, ¬ (¬ Nat.Prime (j + 2) ∧ MachineCriterion (j + 2)) := by
      intro j _ hj
      exact h ⟨j + 2, by omega, hj⟩
    obtain ⟨m, hm, hr⟩ := reaches_candidate (N + 1) hprev
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hr] at hbad
    contradiction
  · rintro ⟨n, hn, hnp, hc⟩
    have hex : ∃ i, ¬ Nat.Prime (i + 2) ∧ MachineCriterion (i + 2) := by
      exact ⟨n - 2, by simpa only [Nat.sub_add_cancel hn] using And.intro hnp hc⟩
    let i := Nat.find hex
    have hw : ¬ Nat.Prime (i + 2) ∧ MachineCriterion (i + 2) := Nat.find_spec hex
    have hprev : ∀ j < i, ¬ (¬ Nat.Prime (j + 2) ∧ MachineCriterion (j + 2)) := by
      intro j hj
      exact Nat.find_min hex hj
    obtain ⟨m, _, hm⟩ := reaches_candidate i hprev
    obtain ⟨k, hk⟩ := candidate_accept (i + 2) (by omega) hw
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

end BBRank.Giuga82
