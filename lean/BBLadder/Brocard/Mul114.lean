import BBLadder.Brocard.Segments114

/-!
# The nested loop of `mul_into`

`f *= n` is compiled as `while f ≠ 0: s2 += 1` (a simple loop, `N15_loop`) followed by
`while s2 ≠ 0: s2 -= 1; copy_add(n, f)`, where `copy_add(n, f)` is itself two simple loops
(`N24_loop`: `n → s`, `N29_loop`: `s → n, f`). One iteration of the outer loop therefore adds `n`
to `f` and leaves `n` and `s` as they were, provided `s = 0` on entry; `s2` iterations add
`n · s2`. This is the one loop of the Brocard program whose body is not a straight line of
increments, so it is proved here by hand with `RAt.iterate`.
-/

namespace BBLadder.Brocard.F114

open Multi Multi.Framework

theorem RAt.cast' {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h

/-- `N35` (`continue.1`, back to the outer loop head) as an `RAt`. -/
theorem N35_rat (R : R8) : RAt [1, 1, 1, 0, 1, 1, 1, 1] R [1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, (Nodes.N35 R z (by gap)).toAReaches⟩

/-- One iteration of the outer loop: `s2 −= 1`, then `copy_add(n, f)`. -/
theorem mul_body (R : R8) (hs : R.s = 0) (h : 1 ≤ R.s2) :
    RAt [1, 1, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 1] {R with s2 := R.s2 - 1, f := R.f + R.n} := by
  have h1 : RAt [1, 1, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 1, 1] {R with s2 := R.s2 - 1} :=
    fun z hz => ⟨_, by gap, (Nodes.N19_pos R z h (by gap)).toAReaches⟩
  have hb := ((N24_loop {R with s2 := R.s2 - 1}).trans (N29_loop _)).trans (N35_rat _)
  refine (h1.trans hb).cast' ?_
  simp only [R8.mk.injEq, true_and, and_true]
  omega

/-- The body iterated `j` times. -/
def mulF (R : R8) : R8 := {R with s2 := R.s2 - 1, f := R.f + R.n}

theorem mulF_iter (R : R8) : ∀ j, mulF^[j] R = {R with s2 := R.s2 - j, f := R.f + R.n * j} := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [mulF, R8.mk.injEq, true_and, and_true]
    constructor
    · ring
    · omega

/-- **`f += n · s2`, `s2 := 0`**, then the loop exit (`continue.0` back to the round head). -/
theorem mul_loop (R : R8) (hs : R.s = 0) :
    RAt [1, 1, 1, 0, 1, 1] R [1, 1, 1, 1] {R with s2 := 0, f := R.f + R.n * R.s2} := by
  have hit := RAt.iterate [1, 1, 1, 0, 1, 1] mulF (fun R => R.s = 0 ∧ 1 ≤ R.s2)
    (fun R hg => mul_body R hg.1 hg.2) R.s2 R (fun k hk => by
      rw [mulF_iter]
      exact ⟨hs, by show 1 ≤ R.s2 - k; omega⟩)
  rw [mulF_iter, Nat.sub_self] at hit
  refine hit.trans ?_
  intro z hz
  have hc := (Nodes.N19_zero {R with s2 := 0, f := R.f + R.n * R.s2} z rfl (by gap)).toAReaches
  exact ⟨_, by gap, hc⟩

end BBLadder.Brocard.F114
