import BBRank.Markov65.Geometry

/-! Finite outer rounds of the real machine. The flag records an earlier outer index, not a second root at the same index. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)
open Arithmetic

abbrev HitAt (z x : ℕ) := GapHit (qval z x) (aval z x)

theorem arith_test (z x : ℕ) (h : Bit) (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) (ha : 0 < aval z x) :
    Tested (HitAt z x) (arithCfg z x h) (qval z x) (aval z x) (gapval z x) h (ones z ++ [0]) [] := by
  have he : aval z x = (aval z x - 1) + 1 := by omega
  exact canonical_positive_candidate z x (aval z x - 1) (gapval z x) h hz hx hc he

theorem arith_hit_halts (z x : ℕ) (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) (hh : HitAt z x) : HaltsFrom machine (arithCfg z x 1) := by
  by_cases ha : aval z x = 0
  · have hq := qval_ge_four hz hx
    have ht := canonical_zero_second z (qval z x - 1) (gapval z x)
    simpa only [arithCfg, ha, show qval z x - 1 + 1 = qval z x by omega] using ht
  · rcases arith_test z x 1 hz hx hc (by omega) with ⟨_, ht⟩ | ⟨hn, _⟩
    · exact ht.2 rfl
    · exact False.elim (hn hh)

/-- If the next cutoff is valid, the current residual is positive and the physical zero-return route cannot occur. -/
theorem candidate_step (z x : ℕ) (h : Bit) (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) (hc' : Cutoff z (x + 1)) :
    HaltsFrom machine (arithCfg z x h) ∨
      ∃ h', Goes (arithCfg z x h) (arithCfg z (x + 1) h') ∧
        (h = 1 → h' = 1) ∧ (HitAt z x → h' = 1) := by
  have hb := (cutoff_succ_iff hc).mp hc'
  have ht := coef_ge_four hz
  rcases arith_test z x h hz hx hc (by omega) with ⟨hh, hr⟩ | ⟨hh, hr⟩
  · fin_cases h
    · exact Or.inr ⟨1, (hr.1 rfl).trans machine (arith_advance_success z x 1 hz hx hc hc'), by simp, by simp⟩
    · exact Or.inl (hr.2 rfl)
  · exact Or.inr ⟨h, hr.trans machine (arith_advance_success z x h hz hx hc hc'), fun he => he,
      fun hp => False.elim (hh hp)⟩

/-- Every candidate finishes its round or genuinely halts; the finite outer bound is x ≤ z. -/
theorem candidate_finish (fuel : ℕ) : ∀ z x (h : Bit), 2 ≤ z → 1 ≤ x → Cutoff z x → z - x = fuel →
    HaltsFrom machine (arithCfg z x h) ∨ ∃ h', Goes (arithCfg z x h) (roundCfg (z + 1) h') := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro z x h hz hx hc hfuel
    by_cases hc' : Cutoff z (x + 1)
    · rcases candidate_step z x h hz hx hc hc' with hh | ⟨h', hr, _, _⟩
      · exact Or.inl hh
      · have hxz := cutoff_x_le_z hz hc'
        rcases ih (z - (x + 1)) (by omega) z (x + 1) h' hz (by omega) hc' rfl with hh | ⟨h'', hr'⟩
        · exact Or.inl (HaltsFrom.of_reaches machine hr hh)
        · exact Or.inr ⟨h'', hr.trans machine hr'⟩
    · by_cases ha : aval z x = 0
      · fin_cases h
        · exact Or.inr ⟨1, arith_zero_first z x hz hx hc ha⟩
        · exact Or.inl (arith_hit_halts z x hz hx hc (by rw [HitAt, ha]; exact gapHit_zero _))
      · rcases arith_test z x h hz hx hc (by omega) with ⟨_, hr⟩ | ⟨_, hr⟩
        · fin_cases h
          · exact Or.inr ⟨1, (hr.1 rfl).trans machine (arith_advance_failure z x 1 hz hx hc hc')⟩
          · exact Or.inl (hr.2 rfl)
        · exact Or.inr ⟨h, hr.trans machine (arith_advance_failure z x h hz hx hc hc')⟩

theorem round_finish (z : ℕ) (hz : 2 ≤ z) (h : Bit) :
    HaltsFrom machine (roundCfg z h) ∨ ∃ h', Goes (roundCfg z h) (roundCfg (z + 1) h') := by
  have hr := round_enter z hz h
  rcases candidate_finish (z - 1) z 1 0 hz (by omega) (cutoff_one hz) rfl with hh | ⟨h', hr'⟩
  · exact Or.inl (HaltsFrom.of_reaches machine hr hh)
  · exact Or.inr ⟨h', hr.trans machine hr'⟩

/-- A set hit flag is justified by an actual earlier outer-index hit. -/
def Seen (z x : ℕ) (h : Bit) : Prop :=
  h = 1 → ∃ j, 1 ≤ j ∧ j < x ∧ Cutoff z j ∧ HitAt z j

theorem first_hit_unset (hu : MarkovUniqueness) (z x : ℕ) (h : Bit)
    (hz : 2 ≤ z) (hx : 1 ≤ x) (hc : Cutoff z x) (hs : Seen z x h) (hh : HitAt z x) : h = 0 := by
  fin_cases h
  · rfl
  · obtain ⟨j, hj, hjx, hcj, hhj⟩ := hs rfl
    have he := (markovUniqueness_iff_gap.mp hu) z j x hz hj hx ⟨hcj, hhj⟩ ⟨hc, hh⟩
    omega

/-- Under the global conjecture, no candidate can take the second-hit edge. Every round still finishes by actual transitions. -/
theorem unique_candidate_finish (hu : MarkovUniqueness) (fuel : ℕ) :
    ∀ z x (h : Bit), 2 ≤ z → 1 ≤ x → Cutoff z x → z - x = fuel → Seen z x h →
      ∃ h', Goes (arithCfg z x h) (roundCfg (z + 1) h') := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro z x h hz hx hc hfuel hseen
    by_cases ha : aval z x = 0
    · have hh : HitAt z x := by rw [HitAt, ha]; exact gapHit_zero _
      have he := first_hit_unset hu z x h hz hx hc hseen hh
      subst h
      exact ⟨1, arith_zero_first z x hz hx hc ha⟩
    · have cont : ∀ h',
          Goes (arithCfg z x h) (cleanAdvance (qval z x) (aval z x) (gapval z x) h' (ones z ++ [0]) []) →
          Seen z (x + 1) h' → ∃ h'', Goes (arithCfg z x h) (roundCfg (z + 1) h'') := by
        intro h' hr hseen'
        by_cases hc' : Cutoff z (x + 1)
        · have hxz := cutoff_x_le_z hz hc'
          obtain ⟨h'', hr'⟩ := ih (z - (x + 1)) (by omega) z (x + 1) h' hz (by omega) hc' rfl hseen'
          exact ⟨h'', hr.trans machine ((arith_advance_success z x h' hz hx hc hc').trans machine hr')⟩
        · exact ⟨h', hr.trans machine (arith_advance_failure z x h' hz hx hc hc')⟩
      rcases arith_test z x h hz hx hc (by omega) with ⟨hh, hr⟩ | ⟨_, hr⟩
      · have he := first_hit_unset hu z x h hz hx hc hseen hh
        apply cont 1 (hr.1 he)
        intro _
        exact ⟨x, hx, by omega, hc, hh⟩
      · apply cont h hr
        intro he
        obtain ⟨j, hj, hjx, hcj, hhj⟩ := hseen he
        exact ⟨j, hj, by omega, hcj, hhj⟩

/-- The entry leg changes state 49 to 26, so the complete round path contains at least one real step. -/
theorem unique_round_progress (hu : MarkovUniqueness) (z : ℕ) (hz : 2 ≤ z) (h : Bit) :
    ∃ h' n, 0 < n ∧ steps machine n (some (roundCfg z h)) = some (roundCfg (z + 1) h') := by
  obtain ⟨h', hr⟩ := unique_candidate_finish hu (z - 1) z 1 0 hz (by omega) (cutoff_one hz) rfl (by intro he; cases he)
  obtain ⟨n, hn⟩ := round_enter z hz h
  have hnpos : 0 < n := by
    by_contra hh
    have hnzero : n = 0 := by omega
    rw [hnzero] at hn
    have he := congrArg (fun c : Multi.Cfg 65 2 => c.q) (Option.some.inj hn)
    change (49 : State) = 26 at he
    exact (by decide : (49 : State) ≠ 26) he
  obtain ⟨m, hm⟩ := hr
  exact ⟨h', m + n, by omega, by rw [steps_add, hn, hm]⟩

end BBRank.Markov65
