import BBRank.WeakCollatz.Program

/-! The shorter comparison budget is complete because a nontrivial shortcut cycle excludes both 1 and 2. No termination claim about arbitrary Collatz orbits is used. -/

namespace BBRank.WeakCollatz43

open BBRank.WeakCollatz Function

/-- A witness that fits strictly inside the new n - 1 comparison budget. -/
def ShortCounterexampleAt (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ p, 1 ≤ p ∧ p ≤ n - 2 ∧ T^[p] n = n

theorem T_orbit_one_two (v : ℕ) (hv : v = 1 ∨ v = 2) (j : ℕ) :
    T^[j] v = 1 ∨ T^[j] v = 2 := by
  induction j with
  | zero => exact hv
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

theorem T_period (n k : ℕ) (hc : T^[k] n = n) (q : ℕ) : T^[k * q] n = n := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iterate_add_apply, hc, ih]

/-- Every point of a shortcut cycle through n ≥ 3 is at least 3. -/
theorem T_cycle_avoids_one_two (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hc : T^[k] n = n) (j : ℕ) : 3 ≤ T^[j] n := by
  have hp := T_iterate_pos (show 1 ≤ n by omega) j
  by_contra h
  have ht : T^[j] n = 1 ∨ T^[j] n = 2 := by omega
  let q := j / k + 1
  have hjq : j ≤ k * q := by
    have h1 := Nat.div_add_mod j k
    have h2 := Nat.mod_lt j hk
    dsimp [q]
    nlinarith
  have hs : T^[k * q] n = T^[k * q - j] (T^[j] n) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hjq]
  rw [T_period n k hc q] at hs
  have ho := T_orbit_one_two (T^[j] n) ht (k * q - j)
  rw [← hs] at ho
  omega

/-- The minimal period of a nontrivial finite orbit is at most its maximum minus two. -/
theorem T_cycle_large_strong (x : ℕ) (hper : x ∈ periodicPts T)
    (havoid : ∀ j, 3 ≤ T^[j] x) :
    ∃ m, m ∈ (Finset.range (minimalPeriod T x)).image (fun j => T^[j] x) ∧
      minimalPeriod T x ≤ m - 2 := by
  classical
  set p := minimalPeriod T x with hp
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts hper
  set S := (Finset.range p).image (fun j => T^[j] x) with hS
  have hne : S.Nonempty := ⟨x, by
    simp only [hS, Finset.mem_image, Finset.mem_range]
    exact ⟨0, hp0, rfl⟩⟩
  refine ⟨S.max' hne, Finset.max'_mem S hne, ?_⟩
  have hcard : S.card = p := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (f := T) (x := x) ha hb hab
  have hsub : S ⊆ Finset.Icc 3 (S.max' hne) := by
    intro y hy
    refine Finset.mem_Icc.mpr ⟨?_, Finset.le_max' S y hy⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact havoid j
  have hb := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at hb
  omega

theorem short_counterexample_of_counterexample (n : ℕ) (h : CounterexampleAt n) :
    ∃ m, ShortCounterexampleAt m := by
  obtain ⟨hn, k, hk, _, hc⟩ := h
  have hper : n ∈ periodicPts T := ⟨k, hk, hc⟩
  have havoid := T_cycle_avoids_one_two n k hn hk hc
  obtain ⟨m, hm, hb⟩ := T_cycle_large_strong n hper havoid
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
  refine ⟨T^[j] n, havoid j, minimalPeriod T n,
    minimalPeriod_pos_of_mem_periodicPts hper, hb, ?_⟩
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, iterate_minimalPeriod]

theorem short_counterexample_of_not_weak (hw : ¬ WeakCollatz) : ∃ m, ShortCounterexampleAt m := by
  classical
  have hex : ∃ n, CounterexampleAt n := by
    by_contra hno
    exact hw (weakCollatz_iff.mpr hno)
  obtain ⟨n, hn⟩ := hex
  exact short_counterexample_of_counterexample n hn

end BBRank.WeakCollatz43
