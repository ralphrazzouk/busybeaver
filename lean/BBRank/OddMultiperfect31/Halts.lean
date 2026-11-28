import BBRank.OddMultiperfect31.Arithmetic
import BBRank.OddMultiperfect31.Boot
import BBRank.Core.Determinism

/-!
# The 31-state machine halts iff an odd multiperfect number exists

The divisor ring of the verified 29-state odd-perfect table subtracts every odd proper divisor of the odd candidate `n` from a budget of capacity `n` with wrap-around, and halts when the budget ends empty, that is when `n` divides the proper-divisor sum, equivalently `n ∣ σ(n)`. Positive progress prevents any unaccounted halt between successive candidate boundaries.
-/

namespace BBRank.OddMultiperfect31
open Turing Multi
open M31 (machine)

/-- The clean entry for the represented odd candidate `2i + 3`: span `2(i + 2)`, capacity `2i + 3`. -/
def candidateCfg (i : ℕ) : Multi.Cfg 31 2 := entryCfg (2 * i + 3) (2 * (i + 2))

theorem round_of (i : ℕ) :
    Goes (candidateCfg i) (judgeCfg (2 * i + 3) (2 * (i + 2)) (wsub (2 * i + 3) (2 * i + 3) (cost (2 * i + 3) 0 (i + 1)))) := by
  have h := round_entry (2 * i + 3) (i + 1) (by omega)
  rwa [show 2 * (i + 1 + 1) = 2 * (i + 2) by omega, show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at h

theorem candidate_next (i : ℕ) (hp : ¬ Multiperfect (2 * i + 3)) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (candidateCfg i)) = some (candidateCfg (i + 1)) := by
  obtain ⟨m, hm⟩ := round_of i
  have hmpos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, steps_zero] at hm
    have he := congrArg Multi.Cfg.q (Option.some.inj hm)
    change (0 : State) = 22 at he
    exact (by decide : (0 : State) ≠ 22) he
  have key := criterion_iff_multiperfect (i + 1) (by omega)
  rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at key
  have hs : 1 ≤ wsub (2 * i + 3) (2 * i + 3) (cost (2 * i + 3) 0 (i + 1)) := by
    by_contra h0
    exact hp (key.mp (by omega))
  obtain ⟨k, hk⟩ := final_next (2 * i + 3) (2 * (i + 2)) _ (by omega) (wsub_le _ _ _ le_rfl) hs
  refine ⟨k + m, by omega, ?_⟩
  unfold candidateCfg at hm ⊢
  rw [steps_add, hm, hk, show 2 * i + 3 + 2 = 2 * (i + 1) + 3 by omega,
    show 2 * (i + 2) + 2 = 2 * (i + 1 + 2) by omega]

theorem reaches_candidate (i : ℕ) (hprev : ∀ j < i, ¬ Multiperfect (2 * j + 3)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 31))) = some (candidateCfg i) := by
  induction i with
  | zero => exact ⟨35, by omega, by simpa [candidateCfg] using boot_steps⟩
  | succ i ih =>
    obtain ⟨m, hm, hrun⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hnext⟩ := candidate_next i (hprev i (by omega))
    exact ⟨k + m, by omega, by rw [steps_add, hrun, hnext]⟩

theorem candidate_halts (i : ℕ) (hp : Multiperfect (2 * i + 3)) :
    ∃ m, steps machine m (some (candidateCfg i)) = none := by
  obtain ⟨m, hm⟩ := round_of i
  have key := criterion_iff_multiperfect (i + 1) (by omega)
  rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at key
  rw [key.mpr hp] at hm
  refine ⟨1 + m, ?_⟩
  rw [steps_add, hm, steps_succ, steps_zero, Option.some_bind, final_zero]

theorem halts_iff_candidate :
    Multi.Halts machine (by decide : 0 < 31) ↔ ∃ i, Multiperfect (2 * i + 3) := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    rw [nth_cfg_eq_steps] at hN
    by_contra hno
    have hp : ∀ i, ¬ Multiperfect (2 * i + 3) := fun i hi => hno ⟨i, hi⟩
    obtain ⟨m, hNm, hm⟩ := reaches_candidate (N + 1) (fun i _ => hp i)
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hm] at hbad
    contradiction
  · intro hex
    let i := Nat.find hex
    have hp : Multiperfect (2 * i + 3) := Nat.find_spec hex
    have hprev : ∀ j < i, ¬ Multiperfect (2 * j + 3) := fun j hj => Nat.find_min hex hj
    obtain ⟨m, _, hm⟩ := reaches_candidate i hprev
    obtain ⟨k, hk⟩ := candidate_halts i hp
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

/-- Full verification of the actual 31-state two-symbol table: it halts iff some odd `n > 1` divides the sum of its divisors. No minimality is claimed. -/
theorem halts_iff_exists_odd_multiperfect :
    Multi.Halts M31.machine (by decide : 0 < 31) ↔ ∃ n : ℕ, Odd n ∧ 1 < n ∧ Multiperfect n := by
  rw [halts_iff_candidate]
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨2 * i + 3, ⟨i + 1, by omega⟩, by omega, hp⟩
  · rintro ⟨n, ⟨k, hk⟩, hn, hp⟩
    have he : n = 2 * (k - 1) + 3 := by omega
    exact ⟨k - 1, he ▸ hp⟩

end BBRank.OddMultiperfect31
