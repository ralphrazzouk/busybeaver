import BBRank.Legendre29.Search
import BBRank.Core.Determinism

/-!
# The actual 29-state machine halts iff Legendre's conjecture fails

The primality gadget, separator-fill modifications, outer loop, and interval arithmetic have all been proved for `M29.machine`. The only finite native computations are table facts and the 19-step boot. Positive progress through every successful interval excludes any hidden halt between macro boundaries.
-/

namespace BBRank.Legendre29

open Multi
open M29 (machine)

/-- Reach every interval preceding the first counterexample, with an unbounded lower bound on elapsed machine steps. -/
theorem reaches_interval (i : ℕ) (hprev : ∀ j < i, Good (j + 1)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 29))) = some (intervalCfg (i + 1)) := by
  induction i with
  | zero =>
    exact ⟨19, by omega, by simpa [intervalCfg] using boot_steps⟩
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := interval_good (i + 1) (by omega) (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- Full unconditional verification of the actual hand-built two-symbol 29-state candidate. -/
theorem halts_iff_not_legendre :
    Multi.Halts M29.machine (by decide : 0 < 29) ↔ ¬ BBRank.Legendre.LegendreConjecture := by
  classical
  constructor
  · rintro ⟨N, hN⟩ hc
    rw [nth_cfg_eq_steps] at hN
    have hg := conjecture_iff_good.mp hc
    obtain ⟨m, hNm, hm⟩ := reaches_interval (N + 1) (fun j _ => hg (j + 1) (by omega))
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hc
    have hex : ∃ i, ¬ Good (i + 1) := by
      by_contra h
      push_neg at h
      apply hc
      apply conjecture_iff_good.mpr
      intro n hn
      have he : n - 1 + 1 = n := by omega
      simpa only [he] using h (n - 1)
    let i := Nat.find hex
    have hbad : ¬ Good (i + 1) := Nat.find_spec hex
    have hprev : ∀ j < i, Good (j + 1) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj h
    obtain ⟨m, _, hm⟩ := reaches_interval i hprev
    obtain ⟨k, hk⟩ := interval_bad (i + 1) (by omega) hbad
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

theorem nonhalts_iff_legendre :
    ¬ Multi.Halts M29.machine (by decide : 0 < 29) ↔ BBRank.Legendre.LegendreConjecture := by
  classical
  rw [halts_iff_not_legendre, not_not]

end BBRank.Legendre29
