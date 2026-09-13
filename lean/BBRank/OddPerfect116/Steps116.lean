import BBRank.OddPerfect116.Segments116


/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.OddPerfect116.F116

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N25_zero_p (R : R7) (h : R.fl = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N25_zero R z h (by gap)⟩
theorem N25_zero_r (R : R7) (h : R.fl = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1] R := (N25_zero_p R h).toRAt

theorem N31_zero_p (R : R7) (h : R.sm = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N31_zero R z h (by gap)⟩
theorem N31_zero_r (R : R7) (h : R.sm = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R := (N31_zero_p R h).toRAt

theorem N3_p (R : R7) : RAtPos [1, 0, 1] R [1, 0, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N3 R z (by gap)⟩
theorem N3_r (R : R7) : RAt [1, 0, 1] R [1, 0, 1, 1] {R with d := R.d + 1} := (N3_p R).toRAt

theorem N9_pos_p (R : R7) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N9_pos R z h (by gap)⟩
theorem N9_pos_r (R : R7) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1] {R with c := R.c - 1} := (N9_pos_p R h).toRAt

theorem N11_zero_p (R : R7) (h : R.c = 0) : RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N11_zero R z h (by gap)⟩
theorem N11_zero_r (R : R7) (h : R.c = 0) : RAt [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1] R := (N11_zero_p R h).toRAt

theorem N11_pos_p (R : R7) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N11_pos R z h (by gap)⟩
theorem N11_pos_r (R : R7) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1] {R with c := R.c - 1} := (N11_pos_p R h).toRAt

theorem N22_zero_p (R : R7) (h : R.r = 0) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N22_zero R z h (by gap)⟩
theorem N22_zero_r (R : R7) (h : R.r = 0) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] R := (N22_zero_p R h).toRAt

theorem N46_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N46 R z (by gap)⟩
theorem N46_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 1] {R with d := R.d + 1} := (N46_p R).toRAt

theorem N55_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N55 R z (by gap)⟩
theorem N55_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1] R := (N55_p R).toRAt

theorem N22_pos_p (R : R7) (h : 1 ≤ R.r) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] {R with r := R.r - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N22_pos R z h (by gap)⟩
theorem N22_pos_r (R : R7) (h : 1 ≤ R.r) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] {R with r := R.r - 1} := (N22_pos_p R h).toRAt

theorem N27_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] {R with r := R.r + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N27 R z (by gap)⟩
theorem N27_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] {R with r := R.r + 1} := (N27_p R).toRAt

theorem N53_zero_p (R : R7) (h : R.fl = 0) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N53_zero R z h (by gap)⟩
theorem N53_zero_r (R : R7) (h : R.fl = 0) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1] R := (N53_zero_p R h).toRAt

theorem N59_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N59 R z (by gap)⟩
theorem N59_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} := (N59_p R).toRAt

theorem N65_pos_p (R : R7) (h : 1 ≤ R.d) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] {R with d := R.d - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N65_pos R z h (by gap)⟩
theorem N65_pos_r (R : R7) (h : 1 ≤ R.d) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] {R with d := R.d - 1} := (N65_pos_p R h).toRAt

theorem N67_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N67 R z (by gap)⟩
theorem N67_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R := (N67_p R).toRAt

theorem N53_pos_p (R : R7) (h : 1 ≤ R.fl) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N53_pos R z h (by gap)⟩
theorem N53_pos_r (R : R7) (h : 1 ≤ R.fl) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} := (N53_pos_p R h).toRAt

theorem N64_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N64 R z (by gap)⟩
theorem N64_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1] R := (N64_p R).toRAt

theorem N25_pos_p (R : R7) (h : 1 ≤ R.fl) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1] {R with fl := R.fl - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N25_pos R z h (by gap)⟩
theorem N25_pos_r (R : R7) (h : 1 ≤ R.fl) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1] {R with fl := R.fl - 1} := (N25_pos_p R h).toRAt

theorem N39_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N39 R z (by gap)⟩
theorem N39_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 1] R := (N39_p R).toRAt

theorem N48_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N48 R z (by gap)⟩
theorem N48_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with n := R.n + 1} := (N48_p R).toRAt

theorem N56_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N56 R z (by gap)⟩
theorem N56_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} := (N56_p R).toRAt

theorem N12_p (R : R7) : RAtPos [1, 1] R [1] R :=
  fun z hz => ⟨_, by gap, Nodes.N12 R z (by gap)⟩
theorem N12_r (R : R7) : RAt [1, 1] R [1] R := (N12_p R).toRAt

theorem N31_pos_p (R : R7) (h : 1 ≤ R.sm) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with sm := R.sm - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N31_pos R z h (by gap)⟩
theorem N31_pos_r (R : R7) (h : 1 ≤ R.sm) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with sm := R.sm - 1} := (N31_pos_p R h).toRAt

theorem N50_p (R : R7) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N50 R z (by gap)⟩
theorem N50_r (R : R7) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1, 1] R := (N50_p R).toRAt

/-! ## Steps -/

/-- `round_body` opening without the `sm`/`c` resets: `d := 1; c += n − 1`. -/
theorem step_round (R : R7) (hs : R.s = 0) (hn : 1 ≤ R.n) :
    RAtPos [1] R [1, 0, 1, 1, 1, 1] {R with d := 1, c := R.c + R.n - 1, s := 0} := by
  refine ((RAtPos.trans_left ((((N1_loop _).trans (N3_r _)).trans (N4_loop _)).trans (N6_loop _)) (N9_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `while c` exits: to the final test. -/
theorem step_div_end (R : R7) (hs : R.s = 0) (hc : R.c = 0) :
    RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1] R := by
  refine ((N11_zero_p _ (by first | assumption | (simp; done) | (simp; omega) | omega))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- next divisor without the `r` reset: `c −= 1; r += n`. -/
theorem step_div_next (R : R7) (hs : R.s = 0) (hc : 1 ≤ R.c) :
    RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] {R with c := R.c - 1, r := R.r + R.n, s := 0} := by
  refine ((RAtPos.trans_right (N11_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) ((N14_loop _).trans (N17_loop _)))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `r = 0`: `d ∣ n`, `sm += d; d += 1`. -/
theorem step_mod_zero (R : R7) (hs : R.s = 0) (hr : R.r = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1] {R with sm := R.sm + R.d, d := R.d + 1, s := 0} := by
  refine ((RAtPos.trans_left ((((N22_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N28_loop _)).trans (N35_loop _)).trans (N46_r _)) (N55_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `r ≥ d`: `r −= d`. -/
theorem step_mod_sub (R : R7) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrd : R.d ≤ R.r) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] {R with r := R.r - R.d, s := 0} := by
  refine ((RAtPos.trans_left (((((((N22_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N27_r _)).trans (N33_loop _)).trans (N43_loop _)).trans (N53_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N59_r _)).trans (N65_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N67_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `0 < r < d`: `d ∤ n`; `d += 1`. -/
theorem step_mod_lt (R : R7) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrd : R.r < R.d) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1] {R with r := 0, d := R.d + 1, fl := 0, s := 0} := by
  refine ((RAtPos.trans_left ((((((((N22_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N27_r _)).trans (N33_loop _)).trans (N43_loop _)).trans (N53_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N58_loop _)).trans (N64_r _)).trans (N46_r _)) (N55_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `sm < n`: not perfect; next odd `n`. -/
theorem step_final_lt (R : R7) (hs : R.s = 0) (hlt : R.sm < R.n) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1] R [1] {R with sm := 0, fl := 0, n := R.n + 2, s := 0} := by
  refine ((RAtPos.trans_left (((((((N15_loop _).trans (N19_loop _)).trans (N25_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N30_loop _)).trans (N39_r _)).trans (N48_r _)).trans (N56_r _)) (N12_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `sm > n`: not perfect; next odd `n`. -/
theorem step_final_gt (R : R7) (hs : R.s = 0) (hgt : R.n < R.sm) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1] R [1] {R with sm := 0, fl := 0, n := R.n + 2, s := 0} := by
  refine ((RAtPos.trans_left ((((((((N15_loop _).trans (N19_loop _)).trans (N25_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N31_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N40_loop _)).trans (N50_r _)).trans (N48_r _)).trans (N56_r _)) (N12_p _))).cast ?_
  try simp only [R7.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.OddPerfect116.F116
