import BBRank.Brocard98.Segments98

/-!
# The two non-simple loops of the 98-state Brocard machine

`sub_loop`: the flag-free subtraction step `while w ≠ 0: w −= 1; if r = 0 then (restore w, leave)
else r −= 1; s += 1`, from its head `N14`. If `w ≤ r` it runs to completion, leaving
`(r − w, 0, s + w)` and continuing at `N14`'s zero exit; if `r < w` it stops when `r` hits zero,
restores `w` from `s`, and leaves the test by `break.5` towards `advance`.

`mul_loop`: `while w ≠ 0: w −= 1; copy_add(n, f)` from `N37`, i.e. `f += n · w`, as in `Mul114`.
-/

namespace BBRank.Brocard98.F98

open Multi Multi.Framework

theorem RAt.cast' {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h

/-- A node lemma with no register effect as an `RAt` (the exit nodes). -/
theorem node_rat {P P' : List (Fin 2)} {R : R6} {zf : ℕ → ℕ}
    (h : ∀ z, P.length + z ≥ 51 → AReachesPos ⟨P, z, R.toList, NREG⟩ ⟨P', zf z, R.toList, NREG⟩)
    (hz : ∀ z, P.length + z ≥ 51 → P'.length + zf z ≥ 51) : RAt P R P' R :=
  fun z hz' => ⟨zf z, hz z hz', (h z hz').toAReaches⟩

theorem N20_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] R :=
  node_rat (fun z hz => Nodes.N20 R z (by gap)) (fun z hz => by gap)
theorem N25_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] {R with s := R.s + 1} :=
  fun z hz => ⟨_, by gap, (Nodes.N25 R z (by gap)).toAReaches⟩
theorem N31_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1] R :=
  node_rat (fun z hz => Nodes.N31 R z (by gap)) (fun z hz => by gap)
theorem N27_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1] R [1, 1, 1, 0, 1, 1] R :=
  node_rat (fun z hz => Nodes.N27 R z (by gap)) (fun z hz => by gap)
theorem N40_r (R : R6) : RAt [1, 1, 1, 1] R [1, 1, 1] R :=
  node_rat (fun z hz => Nodes.N40 R z (by gap)) (fun z hz => by gap)

/-! ## The subtraction step -/

abbrev pSub : List (Fin 2) := [1, 1, 1, 0, 1, 0, 1, 0, 1]

/-- One unit: `w −= 1; r −= 1; s += 1` (needs `r ≥ 1`), back to the head. -/
theorem sub_unit (R : R6) (hw : 1 ≤ R.w) (hr : 1 ≤ R.r) :
    RAt pSub R pSub {R with w := R.w - 1, r := R.r - 1, s := R.s + 1} := by
  have h1 : RAt pSub R [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] {R with w := R.w - 1} :=
    fun z hz => ⟨_, by gap, (Nodes.N14_pos R z hw (by gap)).toAReaches⟩
  have h2 : RAt _ {R with w := R.w - 1} _ {R with w := R.w - 1, r := R.r - 1} :=
    fun z hz => ⟨_, by gap, (Nodes.N16_pos {R with w := R.w - 1} z (by show 1 ≤ R.r; exact hr) (by gap)).toAReaches⟩
  have h3 := N20_r {R with w := R.w - 1, r := R.r - 1}
  have h4 := N25_r {R with w := R.w - 1, r := R.r - 1}
  have h5 := N31_r {R with w := R.w - 1, r := R.r - 1, s := R.s + 1}
  exact (((h1.trans h2).trans h3).trans h4).trans h5

def subF (R : R6) : R6 := {R with w := R.w - 1, r := R.r - 1, s := R.s + 1}

theorem subF_iter (R : R6) : ∀ j, subF^[j] R = {R with w := R.w - j, r := R.r - j, s := R.s + j} := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [subF, R6.mk.injEq, true_and, and_true]
    omega

/-- `w ≤ r`: the step completes, `(r, w, s) ↦ (r − w, 0, s + w)`, at the head with `w = 0`. -/
theorem sub_complete (R : R6) (hwr : R.w ≤ R.r) :
    RAt pSub R pSub {R with w := 0, r := R.r - R.w, s := R.s + R.w} := by
  have hit := RAt.iterate pSub subF (fun R => 1 ≤ R.w ∧ 1 ≤ R.r)
    (fun R hg => sub_unit R hg.1 hg.2) R.w R (fun k hk => by
      rw [subF_iter]; exact ⟨by show 1 ≤ R.w - k; omega, by show 1 ≤ R.r - k; omega⟩)
  rw [subF_iter, Nat.sub_self] at hit
  exact hit

/-- `r < w`: after `r` units the next `w.decnz` succeeds and `r.decnz` fails; restore `w` from
`s` and leave by `break.5` to `advance` (`N24`). Registers: `r = 0`, `s = 0`, and `w = w₀ + s₀ − 1`
(the failing iteration's `w.decnz` is not undone); `w` is dead here and zeroed before the product. -/
theorem sub_underflow (R : R6) (hrw : R.r < R.w) :
    RAt pSub R [1, 1, 1, 0, 1, 1] {R with r := 0, w := R.w + R.s - 1, s := 0} := by
  have hit := RAt.iterate pSub subF (fun R => 1 ≤ R.w ∧ 1 ≤ R.r)
    (fun R hg => sub_unit R hg.1 hg.2) R.r R (fun k hk => by
      rw [subF_iter]; exact ⟨by show 1 ≤ R.w - k; omega, by show 1 ≤ R.r - k; omega⟩)
  rw [subF_iter, Nat.sub_self] at hit
  -- R1 = {w := w − r, r := 0, s := s + r}; one more w.decnz, then r.decnz fails
  have h1 : RAt pSub {R with w := R.w - R.r, r := 0, s := R.s + R.r} _
      {R with w := R.w - R.r - 1, r := 0, s := R.s + R.r} :=
    fun z hz => ⟨_, by gap, (Nodes.N14_pos _ z (by show 1 ≤ R.w - R.r; omega) (by gap)).toAReaches⟩
  have h2 : RAt _ {R with w := R.w - R.r - 1, r := 0, s := R.s + R.r} _
      {R with w := R.w - R.r - 1, r := 0, s := R.s + R.r} :=
    fun z hz => ⟨_, by gap, (Nodes.N16_zero _ z rfl (by gap)).toAReaches⟩
  have h3 := N21_loop {R with w := R.w - R.r - 1, r := 0, s := R.s + R.r}
  have h4 := N27_r {R with w := R.w - R.r - 1 + 1 * (R.s + R.r), r := 0, s := 0}
  refine ((((hit.trans h1).trans h2).trans h3).trans h4).cast' ?_
  simp only [R6.mk.injEq, true_and, and_true]
  omega

/-! ## The multiplication loop -/

abbrev pMul : List (Fin 2) := [1, 1, 1, 0, 1, 1, 1, 1, 1]

theorem N45_rat (R : R6) : RAt [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] R pMul R :=
  fun z hz => ⟨_, by gap, (Nodes.N45 R z (by gap)).toAReaches⟩

/-- One iteration of `while w`: `w −= 1`, then `copy_add(n, f)` (needs `s = 0`). -/
theorem mul_body (R : R6) (hs : R.s = 0) (h : 1 ≤ R.w) :
    RAt pMul R pMul {R with w := R.w - 1, f := R.f + R.n} := by
  have h1 : RAt pMul R _ {R with w := R.w - 1} :=
    fun z hz => ⟨_, by gap, (Nodes.N37_pos R z h (by gap)).toAReaches⟩
  have hb := ((N39_loop {R with w := R.w - 1}).trans (N42_loop _)).trans (N45_rat _)
  refine (h1.trans hb).cast' ?_
  simp only [R6.mk.injEq, true_and, and_true]
  omega

def mulF (R : R6) : R6 := {R with w := R.w - 1, f := R.f + R.n}

theorem mulF_iter (R : R6) : ∀ j, mulF^[j] R = {R with w := R.w - j, f := R.f + R.n * j} := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [mulF, R6.mk.injEq, true_and, and_true]
    constructor
    · ring
    · omega

/-- `f += n · w`, `w := 0`, then the loop exit (`continue.0` back to the round head). -/
theorem mul_loop (R : R6) (hs : R.s = 0) :
    RAt pMul R [1, 1, 1] {R with w := 0, f := R.f + R.n * R.w} := by
  have hit := RAt.iterate pMul mulF (fun R => R.s = 0 ∧ 1 ≤ R.w)
    (fun R hg => mul_body R hg.1 hg.2) R.w R (fun k hk => by
      rw [mulF_iter]; exact ⟨hs, by show 1 ≤ R.w - k; omega⟩)
  rw [mulF_iter, Nat.sub_self] at hit
  refine hit.trans ?_
  have h1 : RAt pMul _ _ {R with w := 0, f := R.f + R.n * R.w} :=
    fun z hz => ⟨_, by gap, (Nodes.N37_zero {R with w := 0, f := R.f + R.n * R.w} z rfl (by gap)).toAReaches⟩
  exact h1.trans (N40_r _)

end BBRank.Brocard98.F98
