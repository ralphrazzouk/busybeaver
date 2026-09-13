import BBRank.OddPerfect29.Arithmetic
import BBRank.OddPerfect29.Boot
import BBRank.Core.Determinism

/-!
# The combined 29-state machine halts iff an odd perfect number exists

Physical capacity is one greater than the represented odd number. Every kernel and shared reset branch is proved against M29, including modulus one and the capacity marker. Positive progress prevents any unaccounted halt between successive candidate boundaries. No even-number search contract or correctness theorem for another machine is used.
-/

namespace BBRank.OddPerfect29
open Turing Multi
open M29 (machine)

def candidateCfg (i : ℕ) : Multi.Cfg 29 2 := entryCfg (2 * (i + 2))

/-- Every unsuccessful odd candidate advances to the complete next clean entry. -/
theorem candidate_next (i : ℕ) (hp : ¬ Nat.Perfect (2 * i + 3)) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (candidateCfg i)) = some (candidateCfg (i + 1)) := by
  obtain ⟨m, hm⟩ := round_entry (i + 1)
  have hmpos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, steps_zero] at hm
    have he := congrArg Multi.Cfg.q (Option.some.inj hm)
    change (0 : State) = 22 at he
    exact (by decide : (0 : State) ≠ 22) he
  have hs : 2 * (i + 2) - cost (2 * i + 3) 0 (i + 1) ≠ 1 := by
    intro h
    exact hp ((criterion_iff_perfect (i + 1)).mp h)
  obtain ⟨k, hk⟩ := final_next (2 * (i + 2)) _ (Nat.sub_le _ _) hs
  refine ⟨k + m, by omega, ?_⟩
  unfold candidateCfg
  rw [show i + 1 + 1 = i + 2 by omega,
    show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at hm
  rw [steps_add, hm, hk, show 2 * (i + 2) + 2 = 2 * (i + 1 + 2) by omega]

/-- Every odd candidate before the first perfect one is reached after at least its index in machine transitions. -/
theorem reaches_candidate (i : ℕ) (hprev : ∀ j < i, ¬ Nat.Perfect (2 * j + 3)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 29))) = some (candidateCfg i) := by
  induction i with
  | zero => exact ⟨40, by omega, by simpa [candidateCfg] using boot_steps⟩
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := candidate_next i (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- On a perfect represented odd number, the uninstrumented machine reaches ONE/0. -/
theorem candidate_halts (i : ℕ) (hp : Nat.Perfect (2 * i + 3)) :
    ∃ m, steps machine m (some (candidateCfg i)) = none := by
  have hr := round_entry (i + 1)
  have hs := (criterion_iff_perfect (i + 1)).mpr hp
  rw [hs] at hr
  obtain ⟨hf, hstop⟩ := final_one (2 * (i + 2))
  obtain ⟨m, hm⟩ := hr.trans machine hf
  refine ⟨1 + m, ?_⟩
  unfold candidateCfg
  rw [steps_add, hm, steps_succ, steps_zero, Option.some_bind, hstop]

theorem halts_iff_candidate :
    Multi.Halts machine (by decide : 0 < 29) ↔ ∃ i, Nat.Perfect (2 * i + 3) := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    rw [nth_cfg_eq_steps] at hN
    by_contra hno
    have hp : ∀ i, ¬ Nat.Perfect (2 * i + 3) := fun i hi => hno ⟨i, hi⟩
    obtain ⟨m, hNm, hm⟩ := reaches_candidate (N + 1) (fun i _ => hp i)
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hex
    let i := Nat.find hex
    have hp : Nat.Perfect (2 * i + 3) := Nat.find_spec hex
    have hprev : ∀ j < i, ¬ Nat.Perfect (2 * j + 3) := fun j hj => Nat.find_min hex hj
    obtain ⟨m, _, hm⟩ := reaches_candidate i hprev
    obtain ⟨k, hk⟩ := candidate_halts i hp
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

/-- Full verification of the actual 29-state two-symbol table, without a minimality claim. -/
theorem halts_iff_exists_odd_natPerfect :
    Multi.Halts M29.machine (by decide : 0 < 29) ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n := by
  rw [halts_iff_candidate]
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨2 * i + 3, ⟨i + 1, by omega⟩, hp⟩
  · rintro ⟨n, ⟨k, hk⟩, hp⟩
    have hk1 : 1 ≤ k := by
      by_contra h
      have he : n = 1 := by omega
      exact not_perfect_one (he ▸ hp)
    have he : n = 2 * (k - 1) + 3 := by omega
    exact ⟨k - 1, he ▸ hp⟩

theorem nonhalts_iff_no_odd_natPerfect :
    ¬ Multi.Halts M29.machine (by decide : 0 < 29) ↔ ∀ n : ℕ, Odd n → ¬ Nat.Perfect n := by
  rw [halts_iff_exists_odd_natPerfect]
  push_neg
  rfl

end BBRank.OddPerfect29
