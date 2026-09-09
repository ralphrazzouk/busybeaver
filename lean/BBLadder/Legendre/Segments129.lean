import BBLadder.Legendre.Loops129

/-!
# The `sub_flag` loops and the straight-line segments -- GENERATED

`tools/gen_segments156.py`.
-/

namespace BBLadder.Legendre.F129

open Multi Multi.Framework

/-- `N58` (`r ≠ 0`): one iteration of the `sub_flag` loop, `r -= 1`. -/
theorem N58_body_pos (R : R9) (hs : 1 ≤ R.s) (hb : 1 ≤ R.r) :
    RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] {R with s := R.s - 1, d := R.d + 1, r := R.r - 1} := by
  intro z hz
  have hc := (Nodes.N58_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N60 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) (by gap)).toAReaches.trans ((Nodes.N62_pos {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) - 2 - 1 - 1 - 1 - 1 - 1 + 5)) hb (by gap)).toAReaches.trans ((Nodes.N65 {{{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} with r := {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1}.r - 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) - 2 - 1 - 1 - 1 - 1 - 1 + 5)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) (by gap)).toAReaches.trans ((Nodes.N70 {{{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} with r := {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1}.r - 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) - 2 - 1 - 1 - 1 - 1 - 1 + 5)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7)) + 1 + 0 + 1 + 1)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N58` (`r = 0`): one iteration of the `sub_flag` loop, the flag is raised. -/
theorem N58_body_zero (R : R9) (hs : 1 ≤ R.s) (hb : R.r = 0) :
    RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1} := by
  intro z hz
  have hc := (Nodes.N58_pos R (z) hs (by gap)).toAReaches.trans ((Nodes.N60 {R with s := R.s - 1} (((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) (by gap)).toAReaches.trans ((Nodes.N62_zero {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} (((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) - 2 - 1 - 1 - 1 - 1 - 1 + 5)) hb (by gap)).toAReaches.trans ((Nodes.N66 {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} (((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) - 2 - 1 - 1 - 1 - 1 - 1 + 5)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7 + 1 + 0)) (by gap)).toAReaches.trans ((Nodes.N70 {{{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1} with fl := {{R with s := R.s - 1} with d := {R with s := R.s - 1}.d + 1}.fl + 1} (((((((((z) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 9)) - 2 - 1 - 1 - 1 - 1 - 1 + 5)) - 2 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 1 + 7 + 1 + 0)) - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 + 10)) (by gap)).toAReaches.trans (AReaches.refl _)))))
  exact ⟨_, by gap, hc⟩

/-- `N58`: the whole `sub_flag` loop. `d` is restored by `s`, `r` loses `min(s, r)`,
and the flag `fl` gains `s − r` (truncated). -/
theorem N58_loop (R : R9) :
    RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1]
      {R with s := 0, d := R.d + R.s, r := R.r - R.s, fl := R.fl + (R.s - R.r)} := by
  -- induction on `s`, generalising the other registers
  suffices h : ∀ (n : ℕ) (R : R9), R.s = n →
      RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1]
        {R with s := 0, d := R.d + n, r := R.r - n, fl := R.fl + (n - R.r)} by
    refine (h R.s R rfl).trans ?_
    intro z hz
    have hc := (Nodes.N58_zero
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
    · refine (N58_body_pos R (by omega) hb).trans ?_
      have := ih {R with s := R.s - 1, d := R.d + 1, r := R.r - 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, d := R.d + 1, r := R.r - 1} with s := 0, d := {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.d + n, r := {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.r - n, fl := {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.fl + (n - {R with s := R.s - 1, d := R.d + 1, r := R.r - 1}.r)} : R9)
          = {R with s := 0, d := R.d + (n + 1), r := R.r - (n + 1), fl := R.fl + (n + 1 - R.r)} := by
        simp only [R9.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _
    · have hb0 : R.r = 0 := by omega
      refine (N58_body_zero R (by omega) hb0).trans ?_
      have := ih {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1} with s := 0, d := {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.d + n, r := {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.r - n, fl := {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.fl + (n - {R with s := R.s - 1, d := R.d + 1, fl := R.fl + 1}.r)} : R9)
          = {R with s := 0, d := R.d + (n + 1), r := R.r - (n + 1), fl := R.fl + (n + 1 - R.r)} := by
        simp only [R9.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _

end BBLadder.Legendre.F129
