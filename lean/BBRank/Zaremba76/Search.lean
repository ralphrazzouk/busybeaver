import BBRank.Zaremba76.Pair

/-! The candidate search. For each `d ≥ 2` the machine tries the pairs `(d - b, b)` for `b = 1, …, d - 1`: an accepted pair merges the input into `(d, 1)` and starts `d + 1`; a rejected pair with `d - b ≥ 2` moves one cell from the `a` block to the `b` block; a rejected pair with `d - b = 1` halts. -/
namespace BBRank.Zaremba76
open Turing Multi
open M76 (machine)

/-- After acceptance the merged input `(d, 1)` is copied next. -/
theorem accept_next (d : ℕ) : Goes (acceptCfg d) (candCfg d 1) := by
  have h := success_alloc d 0 (zeros 0)
  simp only [zeros_append', Nat.add_zero, Nat.zero_add, candCfgR_zeros, accept_pad] at h
  exact h

/-- After rejection with `a ≥ 2` the pair `(a, b) ↦ (a - 1, b + 1)` is copied next. -/
theorem reject_next (a b : ℕ) : Goes (rejectCfg (a + 2) b) (candCfg (a + 1) (b + 1)) := by
  have h := next_alloc a b 0 (zeros 0)
  simp only [zeros_append', Nat.add_zero, Nat.zero_add, candCfgR_zeros, reject_pad] at h
  exact h

/-- After rejection with `a = 1` the machine halts in two steps. -/
theorem reject_halt (b : ℕ) : steps machine 2 (some (rejectCfg 1 b)) = none :=
  next_halt (ones (b + 1))

/-- The first left phase of the pair `(a + 1, b + 1)` decides `phaseOk (a + 1) (b + 1) 5`. -/
theorem first_phase_decides (a b : ℕ) :
    Decides (Lcfg (a + 1) (b + 1) 5 1 (a + 1) (b + 1)) (phaseOk (a + 1) (b + 1) 5)
      (acceptCfg (b + 1 + a + 1)) (rejectCfg (a + 1) (b + 1)) :=
  (phase_decides _ a (b + 1) 5 1 (a + 1) (b + 1) le_rfl (by omega) le_rfl (by omega) (by omega)
    (by omega)).1

/-- Scanning `b` upwards from the first phase of `(a + 1, b + 1)`: some later pair `(a + 1 - i, b + 1 + i)` with `i ≤ a` is accepted, so the merged input `(a + b + 2, 1)` is reached. -/
theorem scan_accept (a : ℕ) : ∀ b, (∃ i, i ≤ a ∧ phaseOk (a + 1 - i) (b + 1 + i) 5) →
    Goes (Lcfg (a + 1) (b + 1) 5 1 (a + 1) (b + 1)) (candCfg (a + b + 2) 1) := by
  induction a with
  | zero =>
    rintro b ⟨i, hi, h⟩
    obtain rfl : i = 0 := by omega
    simp only [Nat.sub_zero, Nat.add_zero] at h
    have h1 := (first_phase_decides 0 b).1 h
    have h2 := accept_next (b + 1 + 0 + 1)
    rw [show b + 1 + 0 + 1 = 0 + b + 2 by omega] at h1 h2
    exact h1.trans machine h2
  | succ a ih =>
    rintro b ⟨i, hi, h⟩
    by_cases h0 : phaseOk (a + 1 + 1) (b + 1) 5
    · have h1 := (first_phase_decides (a + 1) b).1 h0
      have h2 := accept_next (b + 1 + (a + 1) + 1)
      rw [show b + 1 + (a + 1) + 1 = a + 1 + b + 2 by omega] at h1 h2
      exact h1.trans machine h2
    · have h1 := (first_phase_decides (a + 1) b).2 h0
      have h2 := reject_next a (b + 1)
      have h3 := copy_all a (b + 1)
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
        refine ⟨i - 1, ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp only [Nat.sub_zero, Nat.add_zero] at h
          exact absurd h h0
        · omega
      have h4 := ih (b + 1) ⟨i', by omega, by
        rw [show a + 1 - i' = a + 1 + 1 - (i' + 1) by omega, show b + 1 + 1 + i' = b + 1 + (i' + 1) by omega]
        exact h⟩
      rw [show a + (b + 1) + 2 = a + 1 + b + 2 by omega] at h4
      exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-- Scanning `b` upwards from the first phase of `(a + 1, b + 1)`: every pair `(a + 1 - i, b + 1 + i)` with `i ≤ a` is rejected, so the machine halts. -/
theorem scan_halt (a : ℕ) : ∀ b, (∀ i, i ≤ a → ¬ phaseOk (a + 1 - i) (b + 1 + i) 5) →
    ∃ m, steps machine m (some (Lcfg (a + 1) (b + 1) 5 1 (a + 1) (b + 1))) = none := by
  induction a with
  | zero =>
    intro b h
    have h0 := h 0 le_rfl
    simp only [Nat.sub_zero, Nat.add_zero] at h0
    obtain ⟨m, hm⟩ := (first_phase_decides 0 b).2 h0
    exact ⟨2 + m, by rw [steps_add, hm, reject_halt]⟩
  | succ a ih =>
    intro b h
    have h0 := h 0 (by omega)
    simp only [Nat.sub_zero, Nat.add_zero] at h0
    have h1 := (first_phase_decides (a + 1) b).2 h0
    have h2 := reject_next a (b + 1)
    have h3 := copy_all a (b + 1)
    obtain ⟨k, hk⟩ := (h1.trans machine h2).trans machine h3
    obtain ⟨m, hm⟩ := ih (b + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + 1 + 1 - (i + 1) = a + 1 - i by omega, show b + 1 + (i + 1) = b + 1 + 1 + i by omega] at this)
    exact ⟨m + k, by rw [steps_add, hk, hm]⟩

/-- Candidate `d ≥ 2` with an accepted pair: positive progress to candidate `d + 1`. `Copy` and `Lmark` are distinct states, so the copy alone takes at least one step. -/
theorem candidate_next (d : ℕ) (hd : 2 ≤ d) (h : ∃ b, 1 ≤ b ∧ b < d ∧ Ok d b) :
    ∃ m, 1 ≤ m ∧ steps machine m (some (candCfg (d - 1) 1)) = some (candCfg d 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 2 := ⟨d - 2, by omega⟩
  obtain ⟨b, hb, hbd, hok⟩ := h
  obtain ⟨m, hm1, hm⟩ := goes_positive (copy_all a 0) (by change (13 : State) ≠ 60; decide)
  have hs := scan_accept a 0 ⟨b - 1, by omega, by
    unfold Ok at hok
    rwa [show a + 1 - (b - 1) = a + 2 - b by omega, show 0 + 1 + (b - 1) = b by omega]⟩
  obtain ⟨k, hk⟩ := hs
  refine ⟨k + m, by omega, ?_⟩
  rw [steps_add, show a + 2 - 1 = a + 1 by omega, hm, hk]

/-- Candidate `d ≥ 2` with no accepted pair: the machine halts. -/
theorem candidate_halt (d : ℕ) (hd : 2 ≤ d) (h : ∀ b, 1 ≤ b → b < d → ¬ Ok d b) :
    ∃ m, steps machine m (some (candCfg (d - 1) 1)) = none := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 2 := ⟨d - 2, by omega⟩
  obtain ⟨k, hk⟩ := copy_all a 0
  obtain ⟨m, hm⟩ := scan_halt a 0 (fun i hi => by
    have := h (i + 1) (by omega) (by omega)
    unfold Ok at this
    rwa [show a + 2 - (i + 1) = a + 1 - i by omega, show i + 1 = 0 + 1 + i by omega] at this)
  refine ⟨m + k, ?_⟩
  rw [steps_add, show a + 2 - 1 = a + 1 by omega, hk, hm]

end BBRank.Zaremba76
