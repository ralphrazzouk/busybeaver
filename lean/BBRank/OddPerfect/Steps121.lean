import BBRank.OddPerfect.Segments121


/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.OddPerfect.F121

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N28_zero_p (R : R7) (h : R.fl = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N28_zero R z h (by gap)⟩
theorem N28_zero_r (R : R7) (h : R.fl = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] R := (N28_zero_p R h).toRAt

theorem N34_zero_p (R : R7) (h : R.sm = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N34_zero R z h (by gap)⟩
theorem N34_zero_r (R : R7) (h : R.sm = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R := (N34_zero_p R h).toRAt

theorem N5_p (R : R7) : RAtPos [1, 0, 1, 1] R [1, 0, 1, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N5 R z (by gap)⟩
theorem N5_r (R : R7) : RAt [1, 0, 1, 1] R [1, 0, 1, 1, 1] {R with d := R.d + 1} := (N5_p R).toRAt

theorem N13_pos_p (R : R7) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N13_pos R z h (by gap)⟩
theorem N13_pos_r (R : R7) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with c := R.c - 1} := (N13_pos_p R h).toRAt

theorem N15_zero_p (R : R7) (h : R.c = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N15_zero R z h (by gap)⟩
theorem N15_zero_r (R : R7) (h : R.c = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1] R := (N15_zero_p R h).toRAt

theorem N15_pos_p (R : R7) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N15_pos R z h (by gap)⟩
theorem N15_pos_r (R : R7) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1] {R with c := R.c - 1} := (N15_pos_p R h).toRAt

theorem N31_zero_p (R : R7) (h : R.r = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N31_zero R z h (by gap)⟩
theorem N31_zero_r (R : R7) (h : R.r = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] R := (N31_zero_p R h).toRAt

theorem N56_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N56 R z (by gap)⟩
theorem N56_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] {R with d := R.d + 1} := (N56_p R).toRAt

theorem N62_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N62 R z (by gap)⟩
theorem N62_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] R := (N62_p R).toRAt

theorem N31_pos_p (R : R7) (h : 1 ≤ R.r) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with r := R.r - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N31_pos R z h (by gap)⟩
theorem N31_pos_r (R : R7) (h : 1 ≤ R.r) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with r := R.r - 1} := (N31_pos_p R h).toRAt

theorem N36_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1] {R with r := R.r + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N36 R z (by gap)⟩
theorem N36_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1] {R with r := R.r + 1} := (N36_p R).toRAt

theorem N60_zero_p (R : R7) (h : R.fl = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N60_zero R z h (by gap)⟩
theorem N60_zero_r (R : R7) (h : R.fl = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R := (N60_zero_p R h).toRAt

theorem N65_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N65 R z (by gap)⟩
theorem N65_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} := (N65_p R).toRAt

theorem N71_pos_p (R : R7) (h : 1 ≤ R.d) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] {R with d := R.d - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N71_pos R z h (by gap)⟩
theorem N71_pos_r (R : R7) (h : 1 ≤ R.d) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] {R with d := R.d - 1} := (N71_pos_p R h).toRAt

theorem N73_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N73 R z (by gap)⟩
theorem N73_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R := (N73_p R).toRAt

theorem N60_pos_p (R : R7) (h : 1 ≤ R.fl) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N60_pos R z h (by gap)⟩
theorem N60_pos_r (R : R7) (h : 1 ≤ R.fl) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} := (N60_pos_p R h).toRAt

theorem N70_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N70 R z (by gap)⟩
theorem N70_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R := (N70_p R).toRAt

theorem N28_pos_p (R : R7) (h : 1 ≤ R.fl) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1] {R with fl := R.fl - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N28_pos R z h (by gap)⟩
theorem N28_pos_r (R : R7) (h : 1 ≤ R.fl) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1] {R with fl := R.fl - 1} := (N28_pos_p R h).toRAt

theorem N41_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N41 R z (by gap)⟩
theorem N41_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R := (N41_p R).toRAt

theorem N49_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N49 R z (by gap)⟩
theorem N49_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1] {R with n := R.n + 1} := (N49_p R).toRAt

theorem N57_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N57 R z (by gap)⟩
theorem N57_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} := (N57_p R).toRAt

theorem N16_p (R : R7) : RAtPos [1, 1] R [1] R :=
  fun z hz => ⟨_, by gap, Nodes.N16 R z (by gap)⟩
theorem N16_r (R : R7) : RAt [1, 1] R [1] R := (N16_p R).toRAt

theorem N34_pos_p (R : R7) (h : 1 ≤ R.sm) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with sm := R.sm - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N34_pos R z h (by gap)⟩
theorem N34_pos_r (R : R7) (h : 1 ≤ R.sm) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with sm := R.sm - 1} := (N34_pos_p R h).toRAt

theorem N51_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N51 R z (by gap)⟩
theorem N51_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R := (N51_p R).toRAt

/-! ## Steps -/

/-- `round_body` opening: `sm := 0; d := 1; c := n − 1`. -/
theorem step_round (R : R7) (hs : R.s = 0) (hn : 1 ≤ R.n) :
    RAtPos [1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with sm := 0, d := 1, c := R.n - 1, s := 0} := by
  refine ((RAtPos.trans_left ((((((N1_loop _).trans (N3_loop _)).trans (N5_r _)).trans (N6_loop _)).trans (N8_loop _)).trans (N10_loop _)) (N13_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `while c` exits: to the final test. -/
theorem step_div_end (R : R7) (hs : R.s = 0) (hc : R.c = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1] R := by
  refine ((N15_zero_p _ (by first | assumption | (simp; done) | (simp; omega) | omega))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- next divisor: `c −= 1; r := n`. -/
theorem step_div_next (R : R7) (hs : R.s = 0) (hc : 1 ≤ R.c) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] {R with c := R.c - 1, r := R.n, s := 0} := by
  refine ((RAtPos.trans_right (N15_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (((N18_loop _).trans (N21_loop _)).trans (N25_loop _)))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `r = 0`: `d ∣ n`, `sm += d; d += 1`. -/
theorem step_mod_zero (R : R7) (hs : R.s = 0) (hr : R.r = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with sm := R.sm + R.d, d := R.d + 1, s := 0} := by
  refine ((RAtPos.trans_left ((((N31_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N37_loop _)).trans (N47_loop _)).trans (N56_r _)) (N62_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `r ≥ d`: `r −= d`. -/
theorem step_mod_sub (R : R7) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrd : R.d ≤ R.r) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] {R with r := R.r - R.d, s := 0} := by
  refine ((RAtPos.trans_left (((((((N31_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N36_r _)).trans (N45_loop _)).trans (N53_loop _)).trans (N60_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N65_r _)).trans (N71_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N73_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `0 < r < d`: `d ∤ n`; `d += 1`. -/
theorem step_mod_lt (R : R7) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrd : R.r < R.d) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with r := 0, d := R.d + 1, fl := 0, s := 0} := by
  refine ((RAtPos.trans_left ((((((((N31_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N36_r _)).trans (N45_loop _)).trans (N53_loop _)).trans (N60_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N64_loop _)).trans (N70_r _)).trans (N56_r _)) (N62_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `sm < n`: not perfect; next odd `n`. -/
theorem step_final_lt (R : R7) (hs : R.s = 0) (hlt : R.sm < R.n) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1] R [1] {R with sm := 0, fl := 0, n := R.n + 2, s := 0} := by
  refine ((RAtPos.trans_left (((((((N19_loop _).trans (N23_loop _)).trans (N28_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N33_loop _)).trans (N41_r _)).trans (N49_r _)).trans (N57_r _)) (N16_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `sm > n`: not perfect; next odd `n`. -/
theorem step_final_gt (R : R7) (hs : R.s = 0) (hgt : R.n < R.sm) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1] R [1] {R with sm := 0, fl := 0, n := R.n + 2, s := 0} := by
  refine ((RAtPos.trans_left ((((((((N19_loop _).trans (N23_loop _)).trans (N28_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N34_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N42_loop _)).trans (N51_r _)).trans (N49_r _)).trans (N57_r _)) (N16_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.OddPerfect.F121
