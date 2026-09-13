import BBRank.Brocard.Segments114
import BBRank.Brocard.Mul114

/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.Brocard.F114

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N36_zero_p (R : R8) (h : R.r = 0) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N36_zero R z h (by gap)⟩
theorem N36_zero_r (R : R8) (h : R.r = 0) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] R := (N36_zero_p R h).toRAt

theorem N9_pos_p (R : R8) (h : 1 ≤ R.k) : RAtPos [1, 1, 1] R [1, 1, 1, 0, 0, 0, 0, 1] {R with k := R.k - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N9_pos R z h (by gap)⟩
theorem N9_pos_r (R : R8) (h : 1 ≤ R.k) : RAt [1, 1, 1] R [1, 1, 1, 0, 0, 0, 0, 1] {R with k := R.k - 1} := (N9_pos_p R h).toRAt

theorem N10_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 0, 1] R [1, 1, 1, 0, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N10 R z (by gap)⟩
theorem N10_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 0, 1] R [1, 1, 1, 0, 0, 1] R := (N10_p R).toRAt

theorem N9_zero_p (R : R8) (h : R.k = 0) : RAtPos [1, 1, 1] R [1, 1, 1, 0, 0, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N9_zero R z h (by gap)⟩
theorem N9_zero_r (R : R8) (h : R.k = 0) : RAt [1, 1, 1] R [1, 1, 1, 0, 0, 0, 1] R := (N9_zero_p R h).toRAt

theorem N22_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1] {R with r := R.r + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N22 R z (by gap)⟩
theorem N22_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1] {R with r := R.r + 1} := (N22_p R).toRAt

theorem N32_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] {R with w := R.w + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N32 R z (by gap)⟩
theorem N32_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] {R with w := R.w + 1} := (N32_p R).toRAt

theorem N36_pos_p (R : R8) (h : 1 ≤ R.r) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1] {R with r := R.r - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N36_pos R z h (by gap)⟩
theorem N36_pos_r (R : R8) (h : 1 ≤ R.r) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1] {R with r := R.r - 1} := (N36_pos_p R h).toRAt

theorem N38_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] {R with r := R.r + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N38 R z (by gap)⟩
theorem N38_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] {R with r := R.r + 1} := (N38_p R).toRAt

theorem N46_zero_p (R : R8) (h : R.fl = 0) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N46_zero R z h (by gap)⟩
theorem N46_zero_r (R : R8) (h : R.fl = 0) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R := (N46_zero_p R h).toRAt

theorem N49_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with w := R.w + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N49 R z (by gap)⟩
theorem N49_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with w := R.w + 1} := (N49_p R).toRAt

theorem N54_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] {R with w := R.w + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N54 R z (by gap)⟩
theorem N54_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] {R with w := R.w + 1} := (N54_p R).toRAt

theorem N56_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N56 R z (by gap)⟩
theorem N56_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R := (N56_p R).toRAt

theorem N46_pos_p (R : R8) (h : 1 ≤ R.fl) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N46_pos R z h (by gap)⟩
theorem N46_pos_r (R : R8) (h : 1 ≤ R.fl) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} := (N46_pos_p R h).toRAt

theorem N53_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 1, 1, 0, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N53 R z (by gap)⟩
theorem N53_r (R : R8) : RAt [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 1, 1, 0, 0, 1] R := (N53_p R).toRAt

theorem N12_p (R : R8) : RAtPos [1, 1, 1, 0, 0, 1] R [1, 1, 1, 0, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N12 R z (by gap)⟩
theorem N12_r (R : R8) : RAt [1, 1, 1, 0, 0, 1] R [1, 1, 1, 0, 1] {R with n := R.n + 1} := (N12_p R).toRAt

theorem N25_p (R : R8) : RAtPos [1, 1, 1, 1] R [1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N25 R z (by gap)⟩
theorem N25_r (R : R8) : RAt [1, 1, 1, 1] R [1, 1, 1] R := (N25_p R).toRAt

/-! ## Steps -/

/-- `roundStart` with `k > 0`: skip the test. -/
theorem step_round_skip (R : R8) (hs : R.s = 0) (hk : 1 ≤ R.k) :
    RAtPos [1, 1, 1] R [1, 1, 1, 0, 0, 1] {R with k := R.k - 1} := by
  refine ((RAtPos.trans_left (N9_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (N10_p _))).cast ?_
  try simp only [R8.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `roundStart` with `k = 0`: `r := f + 1; w := 1`. -/
theorem step_round_test (R : R8) (hs : R.s = 0) (hk : R.k = 0) :
    RAtPos [1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] {R with r := R.f + 1, w := 1, s := 0} := by
  refine ((RAtPos.trans_left ((((((N9_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N11_loop _)).trans (N14_loop _)).trans (N17_loop _)).trans (N22_r _)).trans (N27_loop _)) (N32_p _))).cast ?_
  try simp only [R8.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `test` with `r ≥ w`: `r −= w; w += 2`. -/
theorem step_test_sub (R : R8) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrw : R.w ≤ R.r) (hfl : R.fl = 0) :
    RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] {R with r := R.r - R.w, w := R.w + 2, s := 0} := by
  refine ((RAtPos.trans_left (((((((N36_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N38_r _)).trans (N41_loop _)).trans (N43_loop _)).trans (N46_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N49_r _)).trans (N54_r _)) (N56_p _))).cast ?_
  try simp only [R8.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `test` with `r < w`: not a square, leave. -/
theorem step_test_break (R : R8) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrw : R.r < R.w) (hfl : R.fl = 0) :
    RAtPos [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1] R [1, 1, 1, 0, 0, 1] {R with r := 0, fl := 0, s := 0} := by
  refine ((RAtPos.trans_left ((((((N36_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N38_r _)).trans (N41_loop _)).trans (N43_loop _)).trans (N46_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N48_loop _)) (N53_p _))).cast ?_
  try simp only [R8.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `advance`: `n += 1; f *= n`. -/
theorem step_advance (R : R8) (hs : R.s = 0) (hs2 : R.s2 = 0) :
    RAtPos [1, 1, 1, 0, 0, 1] R [1, 1, 1] {R with n := R.n + 1, f := R.f * (R.n + 1), s2 := 0, s := 0} := by
  refine ((RAtPos.trans_left (((N12_r _).trans (N15_loop _)).trans (mul_loop _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N25_p _))).cast ?_
  try simp only [R8.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.Brocard.F114
