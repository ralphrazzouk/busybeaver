import BBRank.OddPerfect96.Segments96
import BBRank.OddPerfect96.Hand96

/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.OddPerfect96.F96

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N3_zero_p (R : R5) (h : R.n = 0) : RAtPos [1, 0, 1] R [1, 0, 1, 0, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N3_zero R z h (by gap)⟩
theorem N3_zero_r (R : R5) (h : R.n = 0) : RAt [1, 0, 1] R [1, 0, 1, 0, 0, 1] R := (N3_zero_p R h).toRAt

theorem N7_zero_p (R : R5) (h : R.sm = 0) : RAtPos [1, 0, 1, 0, 0, 1] R [1, 0, 1, 0, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N7_zero R z h (by gap)⟩
theorem N7_zero_r (R : R5) (h : R.sm = 0) : RAt [1, 0, 1, 0, 0, 1] R [1, 0, 1, 0, 0, 1, 1] R := (N7_zero_p R h).toRAt

theorem N1_zero_p (R : R5) (h : R.d = 0) : RAtPos [1] R [1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N1_zero R z h (by gap)⟩
theorem N1_zero_r (R : R5) (h : R.d = 0) : RAt [1] R [1, 0, 1] R := (N1_zero_p R h).toRAt

theorem N1_pos_p (R : R5) (h : 1 ≤ R.d) : RAtPos [1] R [1, 0, 0, 1] {R with d := R.d - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N1_pos R z h (by gap)⟩
theorem N1_pos_r (R : R5) (h : 1 ≤ R.d) : RAt [1] R [1, 0, 0, 1] {R with d := R.d - 1} := (N1_pos_p R h).toRAt

theorem N10_zero_p (R : R5) (h : R.r = 0) : RAtPos [1, 0, 0, 1, 0, 1] R [1, 0, 0, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N10_zero R z h (by gap)⟩
theorem N10_zero_r (R : R5) (h : R.r = 0) : RAt [1, 0, 0, 1, 0, 1] R [1, 0, 0, 1, 0, 1, 0, 1] R := (N10_zero_p R h).toRAt

theorem N24_p (R : R5) : RAtPos [1, 0, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 0, 1, 0, 1, 1] {R with sm := R.sm + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N24 R z (by gap)⟩
theorem N24_r (R : R5) : RAt [1, 0, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 0, 1, 0, 1, 1] {R with sm := R.sm + 1} := (N24_p R).toRAt

theorem N37_p (R : R5) : RAtPos [1, 0, 0, 1, 1] R [1] R :=
  fun z hz => ⟨_, by gap, Nodes.N37 R z (by gap)⟩
theorem N37_r (R : R5) : RAt [1, 0, 0, 1, 1] R [1] R := (N37_p R).toRAt

theorem N10_pos_p (R : R5) (h : 1 ≤ R.r) : RAtPos [1, 0, 0, 1, 0, 1] R [1, 0, 0, 1, 0, 1, 0, 0, 1] {R with r := R.r - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N10_pos R z h (by gap)⟩
theorem N10_pos_r (R : R5) (h : 1 ≤ R.r) : RAt [1, 0, 0, 1, 0, 1] R [1, 0, 0, 1, 0, 1, 0, 0, 1] {R with r := R.r - 1} := (N10_pos_p R h).toRAt

theorem N22_zero_p (R : R5) (h : R.d = 0) : RAtPos [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1] R [1, 0, 0, 1, 0, 1, 0, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N22_zero R z h (by gap)⟩
theorem N22_zero_r (R : R5) (h : R.d = 0) : RAt [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1] R [1, 0, 0, 1, 0, 1, 0, 0, 1, 1] R := (N22_zero_p R h).toRAt

theorem N29_p (R : R5) : RAtPos [1, 0, 0, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N29 R z (by gap)⟩
theorem N29_r (R : R5) : RAt [1, 0, 0, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 0, 1, 0, 1] R := (N29_p R).toRAt

theorem N7_pos_p (R : R5) (h : 1 ≤ R.sm) : RAtPos [1, 0, 1, 0, 0, 1] R [1, 0, 1, 0, 0, 1, 0, 1] {R with sm := R.sm - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N7_pos R z h (by gap)⟩
theorem N7_pos_r (R : R5) (h : 1 ≤ R.sm) : RAt [1, 0, 1, 0, 0, 1] R [1, 0, 1, 0, 0, 1, 0, 1] {R with sm := R.sm - 1} := (N7_pos_p R h).toRAt

theorem N12_p (R : R5) : RAtPos [1, 0, 1, 0, 0, 1, 0, 1] R [1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N12 R z (by gap)⟩
theorem N12_r (R : R5) : RAt [1, 0, 1, 0, 0, 1, 0, 1] R [1, 0, 1, 0, 1] R := (N12_p R).toRAt

theorem N19_p (R : R5) : RAtPos [1, 0, 1, 0, 1] R [1, 0, 1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N19 R z (by gap)⟩
theorem N19_r (R : R5) : RAt [1, 0, 1, 0, 1] R [1, 0, 1, 1] {R with n := R.n + 1} := (N19_p R).toRAt

theorem N45_p (R : R5) : RAtPos [1, 0, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N45 R z (by gap)⟩
theorem N45_r (R : R5) : RAt [1, 0, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} := (N45_p R).toRAt

theorem N48_p (R : R5) : RAtPos [1, 1] R [1] R :=
  fun z hz => ⟨_, by gap, Nodes.N48 R z (by gap)⟩
theorem N48_r (R : R5) : RAt [1, 1] R [1] R := (N48_p R).toRAt

/-! ## Steps -/

/-- `divTop` with `d = 0`: to the final comparison. -/
theorem step_div_end (R : R5) (hs : R.s = 0) (hd : R.d = 0) :
    RAtPos [1] R [1, 0, 1] R := by
  refine ((N1_zero_p _ (by first | assumption | (simp; done) | (simp; omega) | omega))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `divTop` with `d > 0`: `d −= 1; r += n`. -/
theorem step_div_next (R : R5) (hs : R.s = 0) (hd : 1 ≤ R.d) :
    RAtPos [1] R [1, 0, 0, 1, 0, 1] {R with d := R.d - 1, r := R.r + R.n, s := 0} := by
  refine ((RAtPos.trans_right (N1_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) ((N2_loop _).trans (N5_loop _)))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `modTop` with `r = 0`: `D ∣ n`; `d := d + s`, `sm += s + 1`. -/
theorem step_mod_exact (R : R5) (hr : R.r = 0) :
    RAtPos [1, 0, 0, 1, 0, 1] R [1] {R with d := R.d + R.s, sm := R.sm + R.s + 1, s := 0} := by
  refine ((RAtPos.trans_left ((((N10_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N16_loop _)).trans (N24_r _)).trans (N31_loop _)) (N37_p _))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `modTop` with `r − 1 ≥ d + s`: one subtraction of `D`. -/
theorem step_mod_sub (R : R5) (hr : 1 ≤ R.r) (hle : R.d + R.s ≤ R.r - 1) :
    RAtPos [1, 0, 0, 1, 0, 1] R [1, 0, 0, 1, 0, 1] {R with r := R.r - 1 - (R.d + R.s), d := 0, s := R.d + R.s} := by
  refine ((RAtPos.trans_left ((((N10_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N15_loop _)).trans (step_complete _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N22_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N29_p _))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `modTop` with `r − 1 < d + s`: `D ∤ n`; restore `d`. -/
theorem step_mod_under (R : R5) (hr : 1 ≤ R.r) (hlt : R.r - 1 < R.d + R.s) :
    RAtPos [1, 0, 0, 1, 0, 1] R [1] {R with r := 0, d := R.d + R.s, s := 0} := by
  refine ((RAtPos.trans_right (N10_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) ((N15_loop _).trans (step_underflow _ (by first | assumption | (simp; done) | (simp; omega) | omega))))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `final` with `sm > n`: not perfect; `n += 2`, `d := n + 1`. -/
theorem step_final_gt (R : R5) (hs : R.s = 0) (hd : R.d = 0) (hlt : R.n < R.sm) :
    RAtPos [1, 0, 1] R [1] {R with n := R.n + 2, d := R.n + 1, sm := 0, s := 0} := by
  refine ((RAtPos.trans_left (((((((((fin_complete _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N3_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N7_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N12_r _)).trans (N19_r _)).trans (N26_loop _)).trans (N33_loop _)).trans (N39_loop _)).trans (N45_r _)) (N48_p _))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `final` with `sm < n`: not perfect; `n += 2`, `d := n + 1`. -/
theorem step_final_lt (R : R5) (hs : R.s = 0) (hd : R.d = 0) (hlt : R.sm < R.n) :
    RAtPos [1, 0, 1] R [1] {R with n := R.n + 2, d := R.n + 1, sm := 0, s := 0} := by
  refine ((RAtPos.trans_left ((((((fin_underflow _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N19_r _)).trans (N26_loop _)).trans (N33_loop _)).trans (N39_loop _)).trans (N45_r _)) (N48_p _))).cast ?_
  try simp only [R5.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.OddPerfect96.F96
