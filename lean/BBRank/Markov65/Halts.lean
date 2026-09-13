import BBRank.Markov65.Search
import BBRank.Core.Determinism

/-! Full unbounded blank-tape correctness of the promoted 65-state table. Finite halting time is consumed by positive-length real round paths; there are no instantaneous abstract round calls. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

private theorem halt_time_after {c c' : Multi.Cfg 65 2} {n t : ℕ}
    (hr : steps machine n (some c) = some c') (ht : steps machine t (some c) = none) :
    n ≤ t ∧ steps machine (t - n) (some c') = none := by
  have hle : n ≤ t := by
    by_contra hn
    have hh := steps_mono_none machine (show t ≤ n by omega) (some c) ht
    rw [hr] at hh
    cases hh
  refine ⟨hle, ?_⟩
  have he : t - n + n = t := by omega
  rw [← he, steps_add, hr] at ht
  exact ht

theorem haltsFrom_after_reaches {c c' : Multi.Cfg 65 2}
    (hr : Goes c c') (hh : HaltsFrom machine c) : HaltsFrom machine c' := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨t, ht⟩ := hh
  exact ⟨t - n, (halt_time_after hn ht).2⟩

/-- A finite halting time cannot survive infinitely many positive-length, correctly reconstructed rounds. -/
theorem unique_round_nonhalting (hu : MarkovUniqueness) (z : ℕ) (hz : 2 ≤ z) (h : Bit) :
    ¬ HaltsFrom machine (roundCfg z h) := by
  have htime : ∀ t z, 2 ≤ z → ∀ h, steps machine t (some (roundCfg z h)) = none → False := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro z hz h ht
      obtain ⟨h', n, hnpos, hn⟩ := unique_round_progress hu z hz h
      obtain ⟨hnt, ht'⟩ := halt_time_after hn ht
      exact ih (t - n) (by omega) (z + 1) (by omega) h' ht'
  rintro ⟨t, ht⟩
  exact htime t z hz h ht

/-- The actual full 65-state, two-symbol machine halts from blank exactly when the global Markov uniqueness conjecture fails. -/
theorem halts_iff_not_markovUniqueness :
    Multi.Halts M65.machine (by decide : 0 < 65) ↔ ¬ MarkovUniqueness := by
  constructor
  · rintro ⟨t, ht⟩ hu
    have hh : HaltsFrom machine (Multi.init (by decide : 0 < 65)) := by
      refine ⟨t, ?_⟩
      rwa [← nth_cfg_eq_steps]
    exact unique_round_nonhalting hu 2 (by omega) 0 (haltsFrom_after_reaches blank_round hh)
  · intro hn
    obtain ⟨t, ht⟩ := counterexample_halts hn
    exact ⟨t, by rwa [nth_cfg_eq_steps]⟩

end BBRank.Markov65
