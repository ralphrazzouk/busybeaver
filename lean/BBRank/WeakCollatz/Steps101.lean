import BBRank.WeakCollatz.Segments101
import BBRank.WeakCollatz.Halve101

/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.WeakCollatz.F101

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N27_zero_p (R : R5) (h : R.n = 0) : RAtPos [1, 1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N27_zero R z h (by gap)⟩
theorem N27_zero_r (R : R5) (h : R.n = 0) : RAt [1, 1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] R := (N27_zero_p R h).toRAt

theorem N32_zero_p (R : R5) (h : R.t = 0) : RAtPos [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N32_zero R z h (by gap)⟩
theorem N32_zero_r (R : R5) (h : R.t = 0) : RAt [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] R := (N32_zero_p R h).toRAt

theorem N2_p (R : R5) : RAtPos [1, 1] R [1, 1, 0, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N2 R z (by gap)⟩
theorem N2_r (R : R5) : RAt [1, 1] R [1, 1, 0, 1] {R with n := R.n + 1} := (N2_p R).toRAt

theorem N10_zero_p (R : R5) (h : R.ck = 0) : RAtPos [1, 1, 0, 1, 1, 1] R [1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N10_zero R z h (by gap)⟩
theorem N10_zero_r (R : R5) (h : R.ck = 0) : RAt [1, 1, 0, 1, 1, 1] R [1, 1, 1] R := (N10_zero_p R h).toRAt

theorem N13_p (R : R5) : RAtPos [1, 1, 1] R [1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N13 R z (by gap)⟩
theorem N13_r (R : R5) : RAt [1, 1, 1] R [1, 1] R := (N13_p R).toRAt

theorem N10_pos_p (R : R5) (h : 1 ≤ R.ck) : RAtPos [1, 1, 0, 1, 1, 1] R [1, 1, 0, 1, 1, 1, 1] {R with ck := R.ck - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N10_pos R z h (by gap)⟩
theorem N10_pos_r (R : R5) (h : 1 ≤ R.ck) : RAt [1, 1, 0, 1, 1, 1] R [1, 1, 0, 1, 1, 1, 1] {R with ck := R.ck - 1} := (N10_pos_p R h).toRAt

theorem N32_pos_p (R : R5) (h : 1 ≤ R.t) : RAtPos [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1] {R with t := R.t - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N32_pos R z h (by gap)⟩
theorem N32_pos_r (R : R5) (h : 1 ≤ R.t) : RAt [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1] {R with t := R.t - 1} := (N32_pos_p R h).toRAt

theorem N36_p (R : R5) : RAtPos [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1] {R with v := R.v + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N36 R z (by gap)⟩
theorem N36_r (R : R5) : RAt [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1] {R with v := R.v + 1} := (N36_p R).toRAt

theorem N45_p (R : R5) : RAtPos [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N45 R z (by gap)⟩
theorem N45_r (R : R5) : RAt [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] R := (N45_p R).toRAt

theorem N48_p (R : R5) : RAtPos [1, 1, 0, 1, 1, 1, 1, 1] R [1, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N48 R z (by gap)⟩
theorem N48_r (R : R5) : RAt [1, 1, 0, 1, 1, 1, 1, 1] R [1, 1, 0, 1, 1, 1] R := (N48_p R).toRAt

/-! ## Steps -/

/-- `roundStart`: `n += 1; v := n; ck := n`. -/
theorem step_round (R : R5) (hs : R.s = 0) (hck : R.ck = 0) :
    RAtPos [1, 1] R [1, 1, 0, 1, 1, 1] {R with n := R.n + 1, v := R.n + 1, ck := R.n + 1, s := 0} := by
  refine ((RAtPos.trans_right (N2_p _) (((N3_loop _).trans (N5_loop _)).trans (N7_loop _)))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `loopTop` with `ck = 0`: the next round. -/
theorem step_loop_end (R : R5) (hs : R.s = 0) (hck : R.ck = 0) :
    RAtPos [1, 1, 0, 1, 1, 1] R [1, 1] R := by
  refine ((RAtPos.trans_left (N10_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (N13_p _))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `loopTop` with `T v > n`: `ck −= 1; v := T v`, no hit. -/
theorem step_loop_gt (R : R5) (hs : R.s = 0) (hck : 1 ≤ R.ck) (ht : R.t = 0) (hgt : R.n < T R.v) :
    RAtPos [1, 1, 0, 1, 1, 1] R [1, 1, 0, 1, 1, 1] {R with ck := R.ck - 1, v := T R.v, t := 0, s := 0} := by
  refine ((RAtPos.trans_left ((((((((((N10_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (halve_run _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N21_loop _)).trans (cmp_complete _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N27_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N32_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N36_r _)).trans (N41_loop _)).trans (N45_r _)).trans (N43_loop _)) (N48_p _))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `loopTop` with `T v < n`: `ck −= 1; v := T v`, no hit. -/
theorem step_loop_lt (R : R5) (hs : R.s = 0) (hck : 1 ≤ R.ck) (ht : R.t = 0) (hlt : T R.v < R.n) :
    RAtPos [1, 1, 0, 1, 1, 1] R [1, 1, 0, 1, 1, 1] {R with ck := R.ck - 1, v := T R.v, t := 0, s := 0} := by
  refine ((RAtPos.trans_right (N10_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (((halve_run _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N21_loop _)).trans (cmp_underflow _ (by first | assumption | (simp; done) | (simp; omega) | omega))))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.WeakCollatz.F101
