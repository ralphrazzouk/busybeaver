import BBLadder.OddPerfect.Loops121

/-!
# The `sub_flag` loops and the straight-line segments -- GENERATED

`tools/gen_segments156.py`.
-/

namespace BBLadder.OddPerfect.F121

open Multi Multi.Framework

/-- `N23` (`sm ≠ 0`): one iteration of the `sub_flag` loop, `sm -= 1`. -/
theorem N23_body_pos (R : R7) (hs : 1 ≤ R.s) (hb : 1 ≤ R.sm) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] {R with s := R.s - 1, n := R.n + 1, sm := R.sm - 1} := by
  intro z hz
  have hc := (Nodes.N23_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N27 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) (by gap)).toAReaches.trans ((Nodes.N32_pos {{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 + 1)) hb (by gap)).toAReaches.trans ((Nodes.N38 {{{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1} with sm := {{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1}.sm - 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 + 1)) - 2 - 1 - 1 + 1 + 2)) (by gap)).toAReaches.trans ((Nodes.N48 {{{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1} with sm := {{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1}.sm - 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 + 1)) - 2 - 1 - 1 + 1 + 2)) + 1 + 0 + 1 + 1)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N23` (`sm = 0`): one iteration of the `sub_flag` loop, the flag is raised. -/
theorem N23_body_zero (R : R7) (hs : 1 ≤ R.s) (hb : R.sm = 0) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] {R with s := R.s - 1, n := R.n + 1, fl := R.fl + 1} := by
  intro z hz
  have hc := (Nodes.N23_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N27 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) (by gap)).toAReaches.trans ((Nodes.N32_zero {{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 + 1)) hb (by gap)).toAReaches.trans ((Nodes.N39 {{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 + 1)) - 2 - 1 - 1 + 1 + 2 + 1 + 0)) (by gap)).toAReaches.trans ((Nodes.N48 {{{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1} with fl := {{R with s := R.s - 1} with n := {R with s := R.s - 1}.n + 1}.fl + 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 + 1)) - 2 - 1 - 1 + 1 + 2 + 1 + 0)) - 1 - 1 - 1 - 1 - 1 - 1 + 8)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N23`: the whole `sub_flag` loop. `n` is restored by `s`, `sm` loses `min(s, sm)`,
and the flag `fl` gains `s − sm` (truncated). -/
theorem N23_loop (R : R7) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1]
      {R with s := 0, n := R.n + R.s, sm := R.sm - R.s, fl := R.fl + (R.s - R.sm)} := by
  -- induction on `s`, generalising the other registers
  suffices h : ∀ (n : ℕ) (R : R7), R.s = n →
      RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]
        {R with s := 0, n := R.n + n, sm := R.sm - n, fl := R.fl + (n - R.sm)} by
    refine (h R.s R rfl).trans ?_
    intro z hz
    have hc := (Nodes.N23_zero
      {R with s := 0, n := R.n + R.s, sm := R.sm - R.s, fl := R.fl + (R.s - R.sm)} z rfl (by gap)).toAReaches
    exact ⟨_, by gap, hc⟩
  intro n
  induction n with
  | zero =>
    intro R hR
    have : R = {R with s := 0, n := R.n + 0, sm := R.sm - 0, fl := R.fl + (0 - R.sm)} := by
      cases R; simp at hR ⊢; exact hR
    rw [← this]
    exact RAt.refl _ _
  | succ n ih =>
    intro R hR
    by_cases hb : 1 ≤ R.sm
    · refine (N23_body_pos R (by omega) hb).trans ?_
      have := ih {R with s := R.s - 1, n := R.n + 1, sm := R.sm - 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, n := R.n + 1, sm := R.sm - 1} with s := 0, n := {R with s := R.s - 1, n := R.n + 1, sm := R.sm - 1}.n + n, sm := {R with s := R.s - 1, n := R.n + 1, sm := R.sm - 1}.sm - n, fl := {R with s := R.s - 1, n := R.n + 1, sm := R.sm - 1}.fl + (n - {R with s := R.s - 1, n := R.n + 1, sm := R.sm - 1}.sm)} : R7)
          = {R with s := 0, n := R.n + (n + 1), sm := R.sm - (n + 1), fl := R.fl + (n + 1 - R.sm)} := by
        simp only [R7.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _
    · have hb0 : R.sm = 0 := by omega
      refine (N23_body_zero R (by omega) hb0).trans ?_
      have := ih {R with s := R.s - 1, n := R.n + 1, fl := R.fl + 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, n := R.n + 1, fl := R.fl + 1} with s := 0, n := {R with s := R.s - 1, n := R.n + 1, fl := R.fl + 1}.n + n, sm := {R with s := R.s - 1, n := R.n + 1, fl := R.fl + 1}.sm - n, fl := {R with s := R.s - 1, n := R.n + 1, fl := R.fl + 1}.fl + (n - {R with s := R.s - 1, n := R.n + 1, fl := R.fl + 1}.sm)} : R7)
          = {R with s := 0, n := R.n + (n + 1), sm := R.sm - (n + 1), fl := R.fl + (n + 1 - R.sm)} := by
        simp only [R7.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _

/-- `N53` (`r ≠ 0`): one iteration of the `sub_flag` loop, `r -= 1`. -/
theorem N53_body_pos (R : R7) (hs : 1 ≤ R.s) (hb : 1 ≤ R.r) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] {R with s := R.s - 1, d := R.d + 1, r := R.r - 1} := by
  intro z hz
  have hc := (Nodes.N53_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N59 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) (by gap)).toAReaches.trans ((Nodes.N63_pos {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 - 1 - 1 + 3)) hb (by gap)).toAReaches.trans ((Nodes.N67 {{{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} with r := {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1}.r - 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 - 1 - 1 + 3)) - 2 - 1 - 1 - 1 - 1 - 1 + 1 + 5)) (by gap)).toAReaches.trans ((Nodes.N72 {{{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} with r := {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1}.r - 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 - 1 - 1 + 3)) - 2 - 1 - 1 - 1 - 1 - 1 + 1 + 5)) + 1 + 0 + 1 + 1)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N53` (`r = 0`): one iteration of the `sub_flag` loop, the flag is raised. -/
theorem N53_body_zero (R : R7) (hs : 1 ≤ R.s) (hb : R.r = 0) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1} := by
  intro z hz
  have hc := (Nodes.N53_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N59 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) (by gap)).toAReaches.trans ((Nodes.N63_zero {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 - 1 - 1 + 3)) hb (by gap)).toAReaches.trans ((Nodes.N68 {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 - 1 - 1 + 3)) - 2 - 1 - 1 - 1 - 1 - 1 + 1 + 5 + 1 + 0)) (by gap)).toAReaches.trans ((Nodes.N72 {{{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} with fl := {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1}.fl + 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) - 2 - 1 - 1 - 1 + 3)) - 2 - 1 - 1 - 1 - 1 - 1 + 1 + 5 + 1 + 0)) - 1 - 1 - 1 - 1 - 1 - 1 + 8)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N53`: the whole `sub_flag` loop. `d` is restored by `s`, `r` loses `min(s, r)`,
and the flag `fl` gains `s − r` (truncated). -/
theorem N53_loop (R : R7) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1]
      {R with s := 0, d := R.d + R.s, r := R.r - R.s, fl := R.fl + (R.s - R.r)} := by
  -- induction on `s`, generalising the other registers
  suffices h : ∀ (n : ℕ) (R : R7), R.s = n →
      RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1]
        {R with s := 0, d := R.d + n, r := R.r - n, fl := R.fl + (n - R.r)} by
    refine (h R.s R rfl).trans ?_
    intro z hz
    have hc := (Nodes.N53_zero
      {R with s := 0, d := R.d + R.s, r := R.r - R.s, fl := R.fl + (R.s - R.r)} z rfl (by gap)).toAReaches
    exact ⟨_, by gap, hc⟩
  intro n
  induction n with
  | zero =>
    intro R hR
    have : R = {R with s := 0, d := R.d + 0, r := R.r - 0, fl := R.fl + (0 - R.r)} := by
      cases R; simp at hR ⊢; exact hR
    rw [← this]
    exact RAt.refl _ _
  | succ n ih =>
    intro R hR
    by_cases hb : 1 ≤ R.r
    · refine (N53_body_pos R (by omega) hb).trans ?_
      have := ih {R with s := R.s - 1, d := R.d + 1, r := R.r - 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, d := R.d + 1, r := R.r - 1} with s := 0, d := {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.d + n, r := {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.r - n, fl := {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.fl + (n - {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.r)} : R7)
          = {R with s := 0, d := R.d + (n + 1), r := R.r - (n + 1), fl := R.fl + (n + 1 - R.r)} := by
        simp only [R7.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _
    · have hb0 : R.r = 0 := by omega
      refine (N53_body_zero R (by omega) hb0).trans ?_
      have := ih {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1} with s := 0, d := {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.d + n, r := {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.r - n, fl := {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.fl + (n - {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.r)} : R7)
          = {R with s := 0, d := R.d + (n + 1), r := R.r - (n + 1), fl := R.fl + (n + 1 - R.r)} := by
        simp only [R7.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _

end BBLadder.OddPerfect.F121
