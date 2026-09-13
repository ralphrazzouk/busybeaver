import BBRank.OddPerfect43.Arithmetic
import BBRank.Core.Determinism

/-!
# The actual 43-state machine halts iff an odd perfect number exists

All machine-level obligations are discharged by the symbolic macros in this namespace. In particular, no equivalence for an unmerged builder machine, sampled merge assumption, or assumed halting correspondence is used. Positive progress through each round rules out halting between macro boundaries in the no-counterexample direction.
-/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

/-- The `i`-th odd candidate, with the initial accumulator and modulus for its round. -/
def candidateCfg (i : ℕ) : Multi.Cfg 43 2 :=
  testCfg (2 * i + 1) (2 * i + 1) (2 * (2 * i + 1))

/-- Every unsuccessful round consumes at least one machine transition. -/
theorem candidate_next (i : ℕ) (hp : ¬ Nat.Perfect (2 * i + 1)) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (candidateCfg i)) = some (candidateCfg (i + 1)) := by
  have hj := round_to_judge (2 * i)
  obtain ⟨m, hm⟩ := hj
  have hmpos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, steps_zero] at hm
    have he := congrArg Multi.Cfg.q (Option.some.inj hm)
    change (1 : State) = 26 at he
    exact (by decide : (1 : State) ≠ 26) he
  have hs : 2 * (2 * i + 1) - deduction (2 * i + 1) (2 * i + 1) ≠ 1 := by
    intro hs
    exact hp ((criterion_iff_perfect (2 * i + 1) (by omega)).mp hs)
  obtain ⟨k, hk⟩ := judge_next (2 * i) _ hs
  refine ⟨k + m, by omega, ?_⟩
  unfold candidateCfg
  rw [steps_add, hm, hk]
  have he : 2 * i + 3 = 2 * (i + 1) + 1 := by omega
  rw [he]

/-- The machine reaches every candidate before the first perfect one, with an unbounded lower bound on elapsed steps. -/
theorem reaches_candidate (i : ℕ) (hprev : ∀ j < i, ¬ Nat.Perfect (2 * j + 1)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 43))) = some (candidateCfg i) := by
  induction i with
  | zero =>
    obtain ⟨m, hm⟩ := boot
    exact ⟨m, Nat.zero_le _, by simpa [candidateCfg] using hm⟩
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := candidate_next i (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

/-- A perfect candidate reaches the unique undefined transition. -/
theorem candidate_halts (i : ℕ) (hp : Nat.Perfect (2 * i + 1)) :
    ∃ m, steps machine m (some (candidateCfg i)) = none := by
  have hj := round_to_judge (2 * i)
  have hs := (criterion_iff_perfect (2 * i + 1) (by omega)).mpr hp
  rw [hs] at hj
  obtain ⟨hf, hstop⟩ := final_one [] (0 :: (ones (2 * i + 1) ++ [0, 0, 0]))
  have h := hj.trans machine hf
  obtain ⟨m, hm⟩ := h
  refine ⟨1 + m, ?_⟩
  unfold candidateCfg
  rw [steps_add, hm, steps_succ, steps_zero, Option.some_bind, hstop]

/-- Search completeness and soundness at the actual machine level. -/
theorem halts_iff_candidate :
    Multi.Halts machine (by decide : 0 < 43) ↔ ∃ i, Nat.Perfect (2 * i + 1) := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    rw [nth_cfg_eq_steps] at hN
    by_contra hno
    have hp : ∀ i, ¬ Nat.Perfect (2 * i + 1) := fun i hi => hno ⟨i, hi⟩
    obtain ⟨m, hNm, hm⟩ := reaches_candidate (N + 1) (fun i _ => hp i)
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hex
    let i := Nat.find hex
    have hp : Nat.Perfect (2 * i + 1) := Nat.find_spec hex
    have hprev : ∀ j < i, ¬ Nat.Perfect (2 * j + 1) := fun j hj => Nat.find_min hex hj
    obtain ⟨m, _, hm⟩ := reaches_candidate i hprev
    obtain ⟨k, hk⟩ := candidate_halts i hp
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

/-- Unconditional verification of the hand-built, merged, two-symbol 43-state odd-perfect candidate. -/
theorem halts_iff_exists_odd_natPerfect :
    Multi.Halts M43.machine (by decide : 0 < 43) ↔ ∃ n : ℕ, Odd n ∧ Nat.Perfect n := by
  rw [halts_iff_candidate]
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨2 * i + 1, ⟨i, by omega⟩, hp⟩
  · rintro ⟨n, ⟨i, hi⟩, hp⟩
    have he : n = 2 * i + 1 := by omega
    exact ⟨i, he ▸ hp⟩

theorem nonhalts_iff_no_odd_natPerfect :
    ¬ Multi.Halts M43.machine (by decide : 0 < 43) ↔ ∀ n : ℕ, Odd n → ¬ Nat.Perfect n := by
  rw [halts_iff_exists_odd_natPerfect]
  push_neg
  rfl

end BBRank.OddPerfect43
