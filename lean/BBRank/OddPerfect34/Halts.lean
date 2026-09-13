import BBRank.OddPerfect34.Arithmetic
import BBRank.OddPerfect34.Boot
import BBRank.Core.Determinism

/-!
# The actual fixed-span 34-state machine halts iff an odd perfect number exists

This theorem uses the actual g11 boot, the directly proved M34 divisor and saturation kernels, and the complete shared-branch reset. No correctness claim about a 35-state predecessor, a sampled merge, or a different machine is assumed. The only omitted odd candidates are one and three, proved nonperfect in Arithmetic.
-/

namespace BBRank.OddPerfect34
open Turing Multi
open M34 (machine)

/-- The genuine odd search starts at five, not at the boot's synthetic rejected three. -/
def candidateCfg (i : ℕ) : Multi.Cfg 34 2 := phaseCfg 0 (2 * i + 2) (2 * i + 5)

/-- Every unsuccessful round makes positive progress and reaches the complete next proper entry. -/
theorem candidate_next (i : ℕ) (hp : ¬ Nat.Perfect (2 * i + 5)) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (candidateCfg i)) = some (candidateCfg (i + 1)) := by
  obtain ⟨m, hm⟩ := round_to_final (2 * i + 2) (2 * i + 5)
  have hmpos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, steps_zero] at hm
    have he := congrArg Multi.Cfg.q (Option.some.inj hm)
    change (2 : State) = 24 at he
    exact (by decide : (2 : State) ≠ 24) he
  have hs : 2 * i + 5 - cost (2 * i + 5) 0 (2 * i + 2) ≠ 1 := by
    intro h
    exact hp ((criterion_iff_perfect (2 * i + 2)).mp h)
  obtain ⟨k, hk⟩ := final_next (2 * i + 4) _ hs
  refine ⟨k + m, by omega, ?_⟩
  unfold candidateCfg
  rw [steps_add, hm, hk]
  have hr : 2 * i + 4 = 2 * (i + 1) + 2 := by omega
  have hn : 2 * i + 4 + 3 = 2 * (i + 1) + 5 := by omega
  rw [hn, hr]

/-- All candidates preceding the first perfect one are reached, with elapsed time bounded below by their index. -/
theorem reaches_candidate (i : ℕ) (hprev : ∀ j < i, ¬ Nat.Perfect (2 * j + 5)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 34))) = some (candidateCfg i) := by
  induction i with
  | zero =>
    obtain ⟨m, hm⟩ := boot
    exact ⟨m, Nat.zero_le _, by simpa [candidateCfg] using hm⟩
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := candidate_next i (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- A genuine perfect candidate reaches ONE/0 on this machine. -/
theorem candidate_halts (i : ℕ) (hp : Nat.Perfect (2 * i + 5)) :
    ∃ m, steps machine m (some (candidateCfg i)) = none := by
  have hr := round_to_final (2 * i + 2) (2 * i + 5)
  have hs := (criterion_iff_perfect (2 * i + 2)).mpr hp
  rw [hs] at hr
  obtain ⟨hf, hstop⟩ := final_one (2 * i + 5)
  obtain ⟨m, hm⟩ := hr.trans machine hf
  refine ⟨1 + m, ?_⟩
  unfold candidateCfg
  rw [steps_add, hm, steps_succ, steps_zero, Option.some_bind, hstop]

theorem halts_iff_candidate :
    Multi.Halts machine (by decide : 0 < 34) ↔ ∃ i, Nat.Perfect (2 * i + 5) := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    rw [nth_cfg_eq_steps] at hN
    by_contra hno
    have hp : ∀ i, ¬ Nat.Perfect (2 * i + 5) := fun i hi => hno ⟨i, hi⟩
    obtain ⟨m, hNm, hm⟩ := reaches_candidate (N + 1) (fun i _ => hp i)
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hex
    let i := Nat.find hex
    have hp : Nat.Perfect (2 * i + 5) := Nat.find_spec hex
    have hprev : ∀ j < i, ¬ Nat.Perfect (2 * j + 5) := fun j hj => Nat.find_min hex hj
    obtain ⟨m, _, hm⟩ := reaches_candidate i hprev
    obtain ⟨k, hk⟩ := candidate_halts i hp
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

/-- Full unconditional verification of the promoted 34-state two-symbol table. -/
theorem halts_iff_exists_odd_natPerfect :
    Multi.Halts M34.machine (by decide : 0 < 34) ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n := by
  rw [halts_iff_candidate]
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨2 * i + 5, ⟨i + 2, by omega⟩, hp⟩
  · rintro ⟨n, hn, hp⟩
    have hlarge : 5 ≤ n := by
      by_contra h
      exact small_odd_not_perfect n hn (by omega) hp
    obtain ⟨k, hk⟩ := hn
    have he : n = 2 * (k - 2) + 5 := by omega
    exact ⟨k - 2, he ▸ hp⟩

theorem nonhalts_iff_no_odd_natPerfect :
    ¬ Multi.Halts M34.machine (by decide : 0 < 34) ↔ ∀ n : ℕ, Odd n → ¬ Nat.Perfect n := by
  rw [halts_iff_exists_odd_natPerfect]
  push_neg
  rfl

end BBRank.OddPerfect34
