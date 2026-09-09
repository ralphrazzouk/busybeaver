import BBLadder.Markov.Loops156

/-!
# The `sub_flag` loops and the straight-line segments -- GENERATED

`tools/gen_segments156.py`.
-/

namespace BBLadder.Markov.F156

open Multi Multi.Framework

/-- `N67` (`d ≠ 0`): one iteration of the `sub_flag` loop, `d -= 1`. -/
theorem N67_body_pos (R : R10) (hs : 1 ≤ R.s) (hb : 1 ≤ R.d) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] {R with s := R.s - 1, c := R.c + 1, d := R.d - 1} := by
  intro z hz
  have hc := (Nodes.N67_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N72 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) (by gap)).toAReaches.trans ((Nodes.N76_pos {{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 + 4)) hb (by gap)).toAReaches.trans ((Nodes.N82 {{{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1} with d := {{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1}.d - 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 + 4)) - 2 - 1 - 1 - 1 + 1 + 3)) (by gap)).toAReaches.trans ((Nodes.N91 {{{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1} with d := {{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1}.d - 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 + 4)) - 2 - 1 - 1 - 1 + 1 + 3)) + 1 + 0 + 1 + 1)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N67` (`d = 0`): one iteration of the `sub_flag` loop, the flag is raised. -/
theorem N67_body_zero (R : R10) (hs : 1 ≤ R.s) (hb : R.d = 0) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] {R with s := R.s - 1, c := R.c + 1, f := R.f + 1} := by
  intro z hz
  have hc := (Nodes.N67_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N72 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) (by gap)).toAReaches.trans ((Nodes.N76_zero {{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 + 4)) hb (by gap)).toAReaches.trans ((Nodes.N83 {{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 + 4)) - 2 - 1 - 1 - 1 + 1 + 3 + 1 + 0)) (by gap)).toAReaches.trans ((Nodes.N91 {{{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1} with f := {{R with s := R.s - 1} with c := {R with s := R.s - 1}.c + 1}.f + 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 + 4)) - 2 - 1 - 1 - 1 + 1 + 3 + 1 + 0)) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 11)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N67`: the whole `sub_flag` loop. `c` is restored by `s`, `d` loses `min(s, d)`,
and the flag `f` gains `s − d` (truncated). -/
theorem N67_loop (R : R10) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1]
      {R with s := 0, c := R.c + R.s, d := R.d - R.s, f := R.f + (R.s - R.d)} := by
  -- induction on `s`, generalising the other registers
  suffices h : ∀ (n : ℕ) (R : R10), R.s = n →
      RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1]
        {R with s := 0, c := R.c + n, d := R.d - n, f := R.f + (n - R.d)} by
    refine (h R.s R rfl).trans ?_
    intro z hz
    have hc := (Nodes.N67_zero
      {R with s := 0, c := R.c + R.s, d := R.d - R.s, f := R.f + (R.s - R.d)} z rfl (by gap)).toAReaches
    exact ⟨_, by gap, hc⟩
  intro n
  induction n with
  | zero =>
    intro R hR
    have : R = {R with s := 0, c := R.c + 0, d := R.d - 0, f := R.f + (0 - R.d)} := by
      cases R; simp at hR ⊢; exact hR
    rw [← this]
    exact RAt.refl _ _
  | succ n ih =>
    intro R hR
    by_cases hb : 1 ≤ R.d
    · refine (N67_body_pos R (by omega) hb).trans ?_
      have := ih {R with s := R.s - 1, c := R.c + 1, d := R.d - 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, c := R.c + 1, d := R.d - 1} with s := 0, c := {R with s := R.s - 1, c := R.c + 1, d := R.d - 1}.c + n, d := {R with s := R.s - 1, c := R.c + 1, d := R.d - 1}.d - n, f := {R with s := R.s - 1, c := R.c + 1, d := R.d - 1}.f + (n - {R with s := R.s - 1, c := R.c + 1, d := R.d - 1}.d)} : R10)
          = {R with s := 0, c := R.c + (n + 1), d := R.d - (n + 1), f := R.f + (n + 1 - R.d)} := by
        simp only [R10.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _
    · have hb0 : R.d = 0 := by omega
      refine (N67_body_zero R (by omega) hb0).trans ?_
      have := ih {R with s := R.s - 1, c := R.c + 1, f := R.f + 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, c := R.c + 1, f := R.f + 1} with s := 0, c := {R with s := R.s - 1, c := R.c + 1, f := R.f + 1}.c + n, d := {R with s := R.s - 1, c := R.c + 1, f := R.f + 1}.d - n, f := {R with s := R.s - 1, c := R.c + 1, f := R.f + 1}.f + (n - {R with s := R.s - 1, c := R.c + 1, f := R.f + 1}.d)} : R10)
          = {R with s := 0, c := R.c + (n + 1), d := R.d - (n + 1), f := R.f + (n + 1 - R.d)} := by
        simp only [R10.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _

/-- `N75` (`g ≠ 0`): one iteration of the `sub_flag` loop, `g -= 1`. -/
theorem N75_body_pos (R : R10) (hs : 1 ≤ R.s) (hb : 1 ≤ R.g) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] {R with s := R.s - 1, e := R.e + 1, g := R.g - 1} := by
  intro z hz
  have hc := (Nodes.N75_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N80 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) (by gap)).toAReaches.trans ((Nodes.N88_pos {{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 7)) hb (by gap)).toAReaches.trans ((Nodes.N95 {{{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1} with g := {{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1}.g - 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 7)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 6)) (by gap)).toAReaches.trans ((Nodes.N103 {{{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1} with g := {{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1}.g - 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 7)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 6)) + 1 + 0 + 1 + 1)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N75` (`g = 0`): one iteration of the `sub_flag` loop, the flag is raised. -/
theorem N75_body_zero (R : R10) (hs : 1 ≤ R.s) (hb : R.g = 0) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] {R with s := R.s - 1, e := R.e + 1, f := R.f + 1} := by
  intro z hz
  have hc := (Nodes.N75_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N80 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) (by gap)).toAReaches.trans ((Nodes.N88_zero {{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 7)) hb (by gap)).toAReaches.trans ((Nodes.N96 {{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 7)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 6 + 1 + 0)) (by gap)).toAReaches.trans ((Nodes.N103 {{{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1} with f := {{R with s := R.s - 1} with e := {R with s := R.s - 1}.e + 1}.f + 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 10)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 7)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 6 + 1 + 0)) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 11)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N75`: the whole `sub_flag` loop. `e` is restored by `s`, `g` loses `min(s, g)`,
and the flag `f` gains `s − g` (truncated). -/
theorem N75_loop (R : R10) :
    RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1]
      {R with s := 0, e := R.e + R.s, g := R.g - R.s, f := R.f + (R.s - R.g)} := by
  -- induction on `s`, generalising the other registers
  suffices h : ∀ (n : ℕ) (R : R10), R.s = n →
      RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1]
        {R with s := 0, e := R.e + n, g := R.g - n, f := R.f + (n - R.g)} by
    refine (h R.s R rfl).trans ?_
    intro z hz
    have hc := (Nodes.N75_zero
      {R with s := 0, e := R.e + R.s, g := R.g - R.s, f := R.f + (R.s - R.g)} z rfl (by gap)).toAReaches
    exact ⟨_, by gap, hc⟩
  intro n
  induction n with
  | zero =>
    intro R hR
    have : R = {R with s := 0, e := R.e + 0, g := R.g - 0, f := R.f + (0 - R.g)} := by
      cases R; simp at hR ⊢; exact hR
    rw [← this]
    exact RAt.refl _ _
  | succ n ih =>
    intro R hR
    by_cases hb : 1 ≤ R.g
    · refine (N75_body_pos R (by omega) hb).trans ?_
      have := ih {R with s := R.s - 1, e := R.e + 1, g := R.g - 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, e := R.e + 1, g := R.g - 1} with s := 0, e := {R with s := R.s - 1, e := R.e + 1, g := R.g - 1}.e + n, g := {R with s := R.s - 1, e := R.e + 1, g := R.g - 1}.g - n, f := {R with s := R.s - 1, e := R.e + 1, g := R.g - 1}.f + (n - {R with s := R.s - 1, e := R.e + 1, g := R.g - 1}.g)} : R10)
          = {R with s := 0, e := R.e + (n + 1), g := R.g - (n + 1), f := R.f + (n + 1 - R.g)} := by
        simp only [R10.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _
    · have hb0 : R.g = 0 := by omega
      refine (N75_body_zero R (by omega) hb0).trans ?_
      have := ih {R with s := R.s - 1, e := R.e + 1, f := R.f + 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, e := R.e + 1, f := R.f + 1} with s := 0, e := {R with s := R.s - 1, e := R.e + 1, f := R.f + 1}.e + n, g := {R with s := R.s - 1, e := R.e + 1, f := R.f + 1}.g - n, f := {R with s := R.s - 1, e := R.e + 1, f := R.f + 1}.f + (n - {R with s := R.s - 1, e := R.e + 1, f := R.f + 1}.g)} : R10)
          = {R with s := 0, e := R.e + (n + 1), g := R.g - (n + 1), f := R.f + (n + 1 - R.g)} := by
        simp only [R10.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _

end BBLadder.Markov.F156
