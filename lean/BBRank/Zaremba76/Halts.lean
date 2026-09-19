import BBRank.Zaremba76.Search
import BBRank.Zaremba76.Boot
import BBRank.Core.Determinism

/-! Complete unbounded search on the frozen 76-state table. Native computation is confined to the table certificates and the fixed 20-step blank boot. -/
namespace BBRank.Zaremba76
open Multi
open M76 (machine)

/-- `d` has an accepted pair. -/
def HasPair (d : ℕ) : Prop := ∃ b, 1 ≤ b ∧ b < d ∧ Ok d b

/-- Every candidate before the first `d` without an accepted pair is entered, with elapsed time growing without bound. Candidate `d` is `Copy` on the layout `1^(d-1) 0 1 0 0 1^4`. -/
theorem reaches_candidate (i : ℕ) (hprev : ∀ j < i, HasPair (j + 2)) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 76))) = some (candCfg (i + 1) 1) := by
  induction i with
  | zero => exact ⟨20, by omega, boot_steps⟩
  | succ i ih =>
    obtain ⟨m, hm, hr⟩ := ih (fun j hj => hprev j (by omega))
    obtain ⟨k, hk, hn⟩ := candidate_next (i + 2) (by omega) (hprev i (by omega))
    rw [show i + 2 - 1 = i + 1 by omega] at hn
    exact ⟨k + m, by omega, by rw [steps_add, hr, hn]⟩

/-- Halting equivalence for the actual table: the machine halts exactly when some `d ≥ 2` has no accepted pair `(d - b, b)`. -/
theorem halts_iff :
    Multi.Halts M76.machine (by decide : 0 < 76) ↔ ∃ d, 2 ≤ d ∧ ∀ b, 1 ≤ b → b < d → ¬ Ok d b := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    rw [nth_cfg_eq_steps] at hN
    by_contra h
    push_neg at h
    have hprev : ∀ j < N + 1, HasPair (j + 2) := fun j _ => h (j + 2) (by omega)
    obtain ⟨m, hm, hr⟩ := reaches_candidate (N + 1) hprev
    have hbad := steps_mono_none machine (by omega : N ≤ m) _ hN
    rw [hr] at hbad
    contradiction
  · rintro ⟨d, hd, hbad⟩
    have hex : ∃ i, ¬ HasPair (i + 2) := by
      refine ⟨d - 2, ?_⟩
      rw [show d - 2 + 2 = d by omega]
      rintro ⟨b, hb, hbd, hok⟩
      exact hbad b hb hbd hok
    let i := Nat.find hex
    have hi : ¬ HasPair (i + 2) := Nat.find_spec hex
    have hprev : ∀ j < i, HasPair (j + 2) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj h
    obtain ⟨m, _, hm⟩ := reaches_candidate i hprev
    obtain ⟨k, hk⟩ := candidate_halt (i + 2) (by omega) (fun b hb hbd hok => hi ⟨b, hb, hbd, hok⟩)
    rw [show i + 2 - 1 = i + 1 by omega] at hk
    refine ⟨k + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hk]

end BBRank.Zaremba76
