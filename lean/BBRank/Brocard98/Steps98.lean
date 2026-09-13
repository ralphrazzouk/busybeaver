import BBRank.Brocard98.Segments98
import BBRank.Brocard98.Mul98

/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.Brocard98.F98

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N12_zero_p (R : R6) (h : R.r = 0) : RAtPos [1, 1, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N12_zero R z h (by gap)⟩
theorem N12_zero_r (R : R6) (h : R.r = 0) : RAt [1, 1, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 1] R := (N12_zero_p R h).toRAt

theorem N15_zero_p (R : R6) (h : R.h = 0) : RAtPos [1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N15_zero R z h (by gap)⟩
theorem N15_zero_r (R : R6) (h : R.h = 0) : RAt [1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 1, 1] R := (N15_zero_p R h).toRAt

theorem N10_p (R : R6) : RAtPos [1, 1, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1] {R with r := R.r + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N10 R z (by gap)⟩
theorem N10_r (R : R6) : RAt [1, 1, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1] {R with r := R.r + 1} := (N10_p R).toRAt

theorem N15_pos_p (R : R6) (h : 1 ≤ R.h) : RAtPos [1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 1, 0, 1] {R with h := R.h - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N15_pos R z h (by gap)⟩
theorem N15_pos_r (R : R6) (h : 1 ≤ R.h) : RAt [1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 1, 0, 1] {R with h := R.h - 1} := (N15_pos_p R h).toRAt

theorem N18_p (R : R6) : RAtPos [1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R [1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N18 R z (by gap)⟩
theorem N18_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R [1, 1, 1, 0, 1, 1] R := (N18_p R).toRAt

theorem N12_pos_p (R : R6) (h : 1 ≤ R.r) : RAtPos [1, 1, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1] {R with r := R.r - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N12_pos R z h (by gap)⟩
theorem N12_pos_r (R : R6) (h : 1 ≤ R.r) : RAt [1, 1, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1] {R with r := R.r - 1} := (N12_pos_p R h).toRAt

theorem N14_zero_p (R : R6) (h : R.w = 0) : RAtPos [1, 1, 1, 0, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N14_zero R z h (by gap)⟩
theorem N14_zero_r (R : R6) (h : R.w = 0) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] R := (N14_zero_p R h).toRAt

theorem N23_p (R : R6) : RAtPos [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] {R with w := R.w + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N23 R z (by gap)⟩
theorem N23_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] {R with w := R.w + 1} := (N23_p R).toRAt

theorem N29_p (R : R6) : RAtPos [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 1] {R with w := R.w + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N29 R z (by gap)⟩
theorem N29_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 1, 1, 0, 1, 0, 1, 0, 1, 1] {R with w := R.w + 1} := (N29_p R).toRAt

theorem N33_p (R : R6) : RAtPos [1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N33 R z (by gap)⟩
theorem N33_r (R : R6) : RAt [1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 0, 1] R := (N33_p R).toRAt

theorem N24_p (R : R6) : RAtPos [1, 1, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N24 R z (by gap)⟩
theorem N24_r (R : R6) : RAt [1, 1, 1, 0, 1, 1] R [1, 1, 1, 0, 1, 1, 1] {R with n := R.n + 1} := (N24_p R).toRAt

/-! ## Steps -/

/-- `roundStart`: `r := f + 1` (`r` is `0` here; `w` is `0` after the product). -/
theorem step_round (R : R6) (hs : R.s = 0)  :
    RAtPos [1, 1, 1] R [1, 1, 1, 0, 1, 0, 1] {R with r := R.r + R.f + 1, s := 0} := by
  refine ((RAtPos.trans_left ((N5_loop _).trans (N7_loop _)) (N10_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `test` with `r = 0` and `h > 0`: a known solution, `h −= 1`, advance. -/
theorem step_test_hit_go (R : R6) (hs : R.s = 0) (hr : R.r = 0) (hh : 1 ≤ R.h) :
    RAtPos [1, 1, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 1] {R with h := R.h - 1} := by
  refine ((RAtPos.trans_left ((N12_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N15_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N18_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `test` with `r − 1 ≥ w`: `r −= 1 + w; w += 2`. -/
theorem step_test_sub (R : R6) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrw : R.w ≤ R.r - 1) :
    RAtPos [1, 1, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 0, 1] {R with r := R.r - 1 - R.w, w := R.w + 2, s := 0} := by
  refine ((RAtPos.trans_left ((((((N12_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (sub_complete _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N14_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N17_loop _)).trans (N23_r _)).trans (N29_r _)) (N33_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `test` with `r − 1 < w`: not a square, advance. -/
theorem step_test_underflow (R : R6) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrw : R.r - 1 < R.w) :
    RAtPos [1, 1, 1, 0, 1, 0, 1] R [1, 1, 1, 0, 1, 1] {R with r := 0, w := R.w + R.s - 1, s := 0} := by
  refine ((RAtPos.trans_right (N12_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (sub_underflow _ (by first | assumption | (simp; done) | (simp; omega) | omega)))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `advance`: `n += 1; w := 0; f *= n` (with `w` as the scratch). -/
theorem step_advance (R : R6) (hs : R.s = 0)  :
    RAtPos [1, 1, 1, 0, 1, 1] R [1, 1, 1] {R with n := R.n + 1, f := R.f * (R.n + 1), w := 0, s := 0} := by
  refine ((RAtPos.trans_right (N24_p _) (((N30_loop _).trans (N35_loop _)).trans (mul_loop _ (by first | assumption | (simp; done) | (simp; omega) | omega))))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.Brocard98.F98
