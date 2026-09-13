import BBRank.Markov65.Round

/-! Every outer index below a valid later cutoff is visited unless the actual machine has already halted. Two distinct outer-index hits therefore force the shared second-hit edge. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)
open Arithmetic

/-- Reach a later valid index; once set, the hit bit stays set within this round. -/
theorem candidate_to_index (d : ℕ) : ∀ z x (h : Bit), 2 ≤ z → 1 ≤ x → Cutoff z (x + d) →
    HaltsFrom machine (arithCfg z x h) ∨
      ∃ h', Goes (arithCfg z x h) (arithCfg z (x + d) h') ∧ (h = 1 → h' = 1) := by
  induction d with
  | zero =>
    intro z x h hz hx hc
    exact Or.inr ⟨h, ReachesM.refl machine _, fun he => he⟩
  | succ d ih =>
    intro z x h hz hx hc
    have hc0 : Cutoff z x := cutoff_mono (by omega) hc
    have hc1 : Cutoff z (x + 1) := cutoff_mono (by omega) hc
    rcases candidate_step z x h hz hx hc0 hc1 with hh | ⟨h', hr, hm, _⟩
    · exact Or.inl hh
    · have hc' : Cutoff z ((x + 1) + d) := by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hc
      rcases ih z (x + 1) h' hz (by omega) hc' with hh | ⟨h'', hr', hm'⟩
      · exact Or.inl (HaltsFrom.of_reaches machine hr hh)
      · refine Or.inr ⟨h'', ?_, fun he => hm' (hm he)⟩
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr.trans machine hr'

/-- Two different unordered hits in a round force halting from its first candidate. -/
theorem two_hits_halt (z x y : ℕ) (hz : 2 ≤ z) (hx : 1 ≤ x) (hxy : x < y)
    (hcx : Cutoff z x) (hcy : Cutoff z y) (hhx : HitAt z x) (hhy : HitAt z y) :
    HaltsFrom machine (arithCfg z 1 0) := by
  have ex : 1 + (x - 1) = x := by omega
  have hr0 := candidate_to_index (x - 1) z 1 0 hz (by omega) (by simpa only [ex] using hcx)
  rw [ex] at hr0
  rcases hr0 with hh | ⟨h, hr, _⟩
  · exact hh
  · apply HaltsFrom.of_reaches machine hr
    have hcx1 : Cutoff z (x + 1) := cutoff_mono (by omega) hcy
    rcases candidate_step z x h hz hx hcx hcx1 with hh | ⟨h', hr', _, hm⟩
    · exact hh
    · have heh : h' = 1 := hm hhx
      subst h'
      apply HaltsFrom.of_reaches machine hr'
      have ey : (x + 1) + (y - (x + 1)) = y := by omega
      have hr1 := candidate_to_index (y - (x + 1)) z (x + 1) 1 hz (by omega) (by simpa only [ey] using hcy)
      rw [ey] at hr1
      rcases hr1 with hh | ⟨h'', hr'', hm'⟩
      · exact hh
      · have heh' : h'' = 1 := hm' rfl
        subst h''
        exact HaltsFrom.of_reaches machine hr'' (arith_hit_halts z y hz (by omega) hcy hhy)

/-- Every finite round number is reached unless there has already been a real halt. -/
theorem reach_round (n : ℕ) :
    HaltsFrom machine (Multi.init (by decide : 0 < 65)) ∨
      ∃ h, Goes (Multi.init (by decide : 0 < 65)) (roundCfg (n + 2) h) := by
  induction n with
  | zero => exact Or.inr ⟨0, blank_round⟩
  | succ n ih =>
    rcases ih with hh | ⟨h, hr⟩
    · exact Or.inl hh
    · rcases round_finish (n + 2) (by omega) h with hh | ⟨h', hr'⟩
      · exact Or.inl (HaltsFrom.of_reaches machine hr hh)
      · exact Or.inr ⟨h', hr.trans machine hr'⟩

/-- A failure of the global conjecture supplies two distinct outer indices in one finite round; no bounded experiment is used to reach them. -/
theorem counterexample_halts (hn : ¬ MarkovUniqueness) :
    HaltsFrom machine (Multi.init (by decide : 0 < 65)) := by
  classical
  have he : ¬ (∀ z x x', 2 ≤ z → 1 ≤ x → 1 ≤ x' →
      (Cutoff z x ∧ HitAt z x) → (Cutoff z x' ∧ HitAt z x') → x = x') :=
    fun hh => hn (markovUniqueness_iff_gap.mpr hh)
  push_neg at he
  obtain ⟨z, x, y, hz, hx, hy, ⟨hcx, hhx⟩, ⟨hcy, hhy⟩, hne⟩ := he
  have hround : HaltsFrom machine (arithCfg z 1 0) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact two_hits_halt z x y hz hx hlt hcx hcy hhx hhy
    · exact two_hits_halt z y x hz hy hgt hcy hcx hhy hhx
  have hr := reach_round (z - 2)
  rw [show z - 2 + 2 = z by omega] at hr
  rcases hr with hh | ⟨h, hr⟩
  · exact hh
  · exact HaltsFrom.of_reaches machine (hr.trans machine (round_enter z hz h)) hround

end BBRank.Markov65
