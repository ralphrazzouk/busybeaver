import BBRank.Oppermann28.Search
import BBRank.Core.Determinism

/-!
# The actual 28-state machine halts iff Oppermann's conjecture fails

The primality gadget (with the 29's `g1` merged into `g9`), separator-fill modifications, half-rate copy, outer loop, and quarter-square arithmetic have all been proved for `M28.machine`. The only finite native computations are table facts and the 57-step boot. Positive progress through every successful interval excludes any hidden halt between macro boundaries.
-/

namespace BBRank.Oppermann28

open Multi
open M28 (machine)
open BBRank.Oppermann (Good OppermannConjecture conjecture_iff_good_from_four)

/-- Reach every interval preceding the first counterexample, with an unbounded lower bound on elapsed machine steps. -/
theorem reaches_interval (i : ℕ) (hprev : ∀ j < i, Good (j + 4)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 28))) = some (intervalCfg (i + 4)) := by
  induction i with
  | zero =>
    refine ⟨57, by omega, ?_⟩
    rw [boot_steps]
    rfl
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := interval_good (i + 4) (by omega) (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- Full unconditional verification of the actual hand-built two-symbol 28-state candidate. -/
theorem halts_iff_not_oppermann :
    Multi.Halts M28.machine (by decide : 0 < 28) ↔ ¬ OppermannConjecture := by
  classical
  constructor
  · rintro ⟨N, hN⟩ hc
    rw [nth_cfg_eq_steps] at hN
    have hg := conjecture_iff_good_from_four.mp hc
    obtain ⟨m, hNm, hm⟩ := reaches_interval (N + 1) (fun j _ => hg (j + 4) (by omega))
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hc
    have hex : ∃ i, ¬ Good (i + 4) := by
      by_contra h
      push_neg at h
      apply hc
      apply conjecture_iff_good_from_four.mpr
      intro k hk
      have he : k - 4 + 4 = k := by omega
      simpa only [he] using h (k - 4)
    let i := Nat.find hex
    have hbad : ¬ Good (i + 4) := Nat.find_spec hex
    have hprev : ∀ j < i, Good (j + 4) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj h
    obtain ⟨m, _, hm⟩ := reaches_interval i hprev
    obtain ⟨k, hk⟩ := interval_bad (i + 4) (by omega) hbad
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

theorem nonhalts_iff_oppermann :
    ¬ Multi.Halts M28.machine (by decide : 0 < 28) ↔ OppermannConjecture := by
  classical
  rw [halts_iff_not_oppermann, not_not]

end BBRank.Oppermann28
