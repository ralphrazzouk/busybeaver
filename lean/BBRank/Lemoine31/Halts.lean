import BBRank.Lemoine31.Search
import BBRank.Core.Determinism

/-!
# The actual 31-state machine halts iff Lemoine's conjecture fails

The primality gadget with its Lemoine exits, both composite paths, the destructive double copy, and the pair search have all been proved for `M31.machine`. The only finite native computations are table facts and the 37-step boot. Positive progress through every representable `n` excludes any hidden halt between macro boundaries.
-/

namespace BBRank.Lemoine31

open Multi
open M31 (machine)
open BBRank.Lemoine (Good LemoineConjecture conjecture_iff_good)

/-- Reach every round preceding the first counterexample, with an unbounded lower bound on elapsed machine steps. -/
theorem reaches_round (i : ℕ) (hprev : ∀ j < i, Good (j + 1)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 31))) = some (roundCfg (i + 1)) := by
  induction i with
  | zero =>
    refine ⟨37, by omega, ?_⟩
    rw [boot_steps]
    rfl
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := round_good (i + 1) (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- Full unconditional verification of the actual hand-built two-symbol 31-state candidate. -/
theorem halts_iff_not_lemoine :
    Multi.Halts M31.machine (by decide : 0 < 31) ↔ ¬ LemoineConjecture := by
  classical
  constructor
  · rintro ⟨N, hN⟩ hc
    rw [nth_cfg_eq_steps] at hN
    have hg := conjecture_iff_good.mp hc
    obtain ⟨m, hNm, hm⟩ := reaches_round (N + 1) (fun j _ => hg (j + 1) (by omega))
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hc
    have hex : ∃ i, ¬ Good (i + 1) := by
      by_contra h
      push_neg at h
      apply hc
      apply conjecture_iff_good.mpr
      intro i hi
      have he : i - 1 + 1 = i := by omega
      simpa only [he] using h (i - 1)
    let i := Nat.find hex
    have hbad : ¬ Good (i + 1) := Nat.find_spec hex
    have hprev : ∀ j < i, Good (j + 1) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj h
    obtain ⟨m, _, hm⟩ := reaches_round i hprev
    obtain ⟨k, hk⟩ := round_bad (i + 1) hbad
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

theorem nonhalts_iff_lemoine :
    ¬ Multi.Halts M31.machine (by decide : 0 < 31) ↔ LemoineConjecture := by
  classical
  rw [halts_iff_not_lemoine, not_not]

end BBRank.Lemoine31
