import BBRank.Legendre26.Search
import BBRank.Core.Determinism

/-!
# The actual 26-state machine halts iff Legendre's conjecture fails

The primality gadget, separator-fill rows, outer loop, and interval arithmetic have all been proved for `M26.machine`. The only finite native computations are table facts and the 64-step boot. The boot lands on the interval `n = 2` (candidates `4 .. 8`), so the interval induction starts there and `Good 1` is checked directly. Positive progress through every successful interval excludes any hidden halt between macro boundaries.
-/

namespace BBRank.Legendre26

open Multi
open M26 (machine)

/-- Reach every interval preceding the first counterexample, with an unbounded lower bound on elapsed machine steps. -/
theorem reaches_interval (i : ℕ) (hprev : ∀ j < i, Good (j + 2)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 26))) = some (intervalCfg (i + 2)) := by
  induction i with
  | zero =>
    refine ⟨64, by omega, ?_⟩
    rw [boot_steps]
    rfl
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := interval_good (i + 2) (by omega) (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- Full unconditional verification of the actual hand-built two-symbol 26-state candidate. -/
theorem halts_iff_not_legendre :
    Multi.Halts M26.machine (by decide : 0 < 26) ↔ ¬ BBRank.Legendre.LegendreConjecture := by
  classical
  constructor
  · rintro ⟨N, hN⟩ hc
    rw [nth_cfg_eq_steps] at hN
    have hg := conjecture_iff_good_from_two.mp hc
    obtain ⟨m, hNm, hm⟩ := reaches_interval (N + 1) (fun j _ => hg (j + 2) (by omega))
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hc
    have hex : ∃ i, ¬ Good (i + 2) := by
      by_contra h
      push_neg at h
      apply hc
      apply conjecture_iff_good_from_two.mpr
      intro n hn
      have he : n - 2 + 2 = n := by omega
      simpa only [he] using h (n - 2)
    let i := Nat.find hex
    have hbad : ¬ Good (i + 2) := Nat.find_spec hex
    have hprev : ∀ j < i, Good (j + 2) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj h
    obtain ⟨m, _, hm⟩ := reaches_interval i hprev
    obtain ⟨k, hk⟩ := interval_bad (i + 2) (by omega) hbad
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

theorem nonhalts_iff_legendre :
    ¬ Multi.Halts M26.machine (by decide : 0 < 26) ↔ BBRank.Legendre.LegendreConjecture := by
  classical
  rw [halts_iff_not_legendre, not_not]

end BBRank.Legendre26
