import BBRank.Legendre97.Segments97
import BBRank.Legendre97.Hand97

/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.Legendre97.F97

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N10_zero_p (R : R6) (h : R.cnt = 0) : RAtPos [0, 1, 1, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N10_zero R z h (by gap)⟩
theorem N10_zero_r (R : R6) (h : R.cnt = 0) : RAt [0, 1, 1, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 1] R := (N10_zero_p R h).toRAt

theorem N5_p (R : R6) : RAtPos [0, 1, 1] R [0, 1, 1, 1] {R with cnt := R.cnt + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N5 R z (by gap)⟩
theorem N5_r (R : R6) : RAt [0, 1, 1] R [0, 1, 1, 1] {R with cnt := R.cnt + 1} := (N5_p R).toRAt

theorem N8_p (R : R6) : RAtPos [0, 1, 1, 1] R [0, 1, 1, 1, 1] {R with cnt := R.cnt + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N8 R z (by gap)⟩
theorem N8_r (R : R6) : RAt [0, 1, 1, 1] R [0, 1, 1, 1, 1] {R with cnt := R.cnt + 1} := (N8_p R).toRAt

theorem N9_p (R : R6) : RAtPos [0, 1, 1, 1, 1] R [0, 1, 1, 1, 1, 1] {R with t := R.t + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N9 R z (by gap)⟩
theorem N9_r (R : R6) : RAt [0, 1, 1, 1, 1] R [0, 1, 1, 1, 1, 1] {R with t := R.t + 1} := (N9_p R).toRAt

theorem N10_pos_p (R : R6) (h : 1 ≤ R.cnt) : RAtPos [0, 1, 1, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1] {R with cnt := R.cnt - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N10_pos R z h (by gap)⟩
theorem N10_pos_r (R : R6) (h : 1 ≤ R.cnt) : RAt [0, 1, 1, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1] {R with cnt := R.cnt - 1} := (N10_pos_p R h).toRAt

theorem N11_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1] {R with w := R.w + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N11 R z (by gap)⟩
theorem N11_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1] {R with w := R.w + 1} := (N11_p R).toRAt

theorem N15_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with r := R.r + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N15 R z (by gap)⟩
theorem N15_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with r := R.r + 1} := (N15_p R).toRAt

theorem N17_zero_p (R : R6) (h : R.d = 0) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N17_zero R z h (by gap)⟩
theorem N17_zero_r (R : R6) (h : R.d = 0) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] R := (N17_zero_p R h).toRAt

theorem N20_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] R [1] R :=
  fun z hz => ⟨_, by gap, Nodes.N20 R z (by gap)⟩
theorem N20_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] R [1] R := (N20_p R).toRAt

theorem N23_p (R : R6) : RAtPos [1] R [] R :=
  fun z hz => ⟨_, by gap, Nodes.N23 R z (by gap)⟩
theorem N23_r (R : R6) : RAt [1] R [] R := (N23_p R).toRAt

theorem N17_pos_p (R : R6) (h : 1 ≤ R.d) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1] {R with d := R.d - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N17_pos R z h (by gap)⟩
theorem N17_pos_r (R : R6) (h : 1 ≤ R.d) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1] {R with d := R.d - 1} := (N17_pos_p R h).toRAt

theorem N22_zero_p (R : R6) (h : R.r = 0) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N22_zero R z h (by gap)⟩
theorem N22_zero_r (R : R6) (h : R.r = 0) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R := (N22_zero_p R h).toRAt

theorem N26_pos_p (R : R6) (h : 1 ≤ R.s) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] {R with s := R.s - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N26_pos R z h (by gap)⟩
theorem N26_pos_r (R : R6) (h : 1 ≤ R.s) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] {R with s := R.s - 1} := (N26_pos_p R h).toRAt

theorem N33_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N33 R z (by gap)⟩
theorem N33_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 1] R := (N33_p R).toRAt

theorem N39_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N39 R z (by gap)⟩
theorem N39_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1] R := (N39_p R).toRAt

theorem N26_zero_p (R : R6) (h : R.s = 0) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N26_zero R z h (by gap)⟩
theorem N26_zero_r (R : R6) (h : R.s = 0) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] R := (N26_zero_p R h).toRAt

theorem N35_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N35 R z (by gap)⟩
theorem N35_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R := (N35_p R).toRAt

theorem N22_pos_p (R : R6) (h : 1 ≤ R.r) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] {R with r := R.r - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N22_pos R z h (by gap)⟩
theorem N22_pos_r (R : R6) (h : 1 ≤ R.r) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] {R with r := R.r - 1} := (N22_pos_p R h).toRAt

theorem N25_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] {R with t := R.t + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N25 R z (by gap)⟩
theorem N25_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] {R with t := R.t + 1} := (N25_p R).toRAt

theorem N31_zero_p (R : R6) (h : R.d = 0) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N31_zero R z h (by gap)⟩
theorem N31_zero_r (R : R6) (h : R.d = 0) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] R := (N31_zero_p R h).toRAt

theorem N38_p (R : R6) : RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N38 R z (by gap)⟩
theorem N38_r (R : R6) : RAt [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R := (N38_p R).toRAt

/-! ## Steps -/

/-- `roundStart` (the round's tail): skip the untested candidates, `cnt := w + 2`, `t += 1`. -/
theorem step_round (R : R6)  :
    RAtPos [] R [0, 1, 1, 1, 1, 1] {R with t := R.t + R.cnt + 1, cnt := R.w + R.cnt + 2, w := 0} := by
  refine ((RAtPos.trans_left ((((N0_loop _).trans (N2_loop _)).trans (N5_r _)).trans (N8_r _)) (N9_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `candTop` with `cnt > 0`: `P := t + 1` into `r`, `d := t`. -/
theorem step_cand_next (R : R6) (hc : 1 ≤ R.cnt) :
    RAtPos [0, 1, 1, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with cnt := R.cnt - 1, w := R.w + 1, r := R.r + R.t + 1, d := R.d + R.t, t := 0} := by
  refine ((RAtPos.trans_left (((N10_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N11_r _)).trans (N13_loop _)) (N15_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `divTop` with `d = 0`: `P` is prime, leave the candidate loop. -/
theorem step_div_prime (R : R6) (hd : R.d = 0) :
    RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [] R := by
  refine ((RAtPos.trans_left ((N17_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N20_r _)) (N23_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `divTop` with `d > 0`: test `D = d`; `r := t + r`. -/
theorem step_div_next (R : R6) (hd : 1 ≤ R.d) :
    RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] {R with d := R.d - 1, r := R.r + R.t, t := 0} := by
  refine ((RAtPos.trans_right (N17_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (N19_loop _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `modTop` with `r = 0`, `s > 0`: a proper divisor, composite; next candidate. -/
theorem step_mod_exact_comp (R : R6) (hr : R.r = 0) (hs : 1 ≤ R.s) :
    RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1] {R with s := 0} := by
  refine ((RAtPos.trans_left ((((N22_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N26_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N28_loop _)).trans (N33_r _)) (N39_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `modTop` with `r = 0 = s`: `D = 1`; back to the divisor loop head (which falls out). -/
theorem step_mod_exact_prime (R : R6) (hr : R.r = 0) (hs : R.s = 0) :
    RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R := by
  refine ((RAtPos.trans_left (((N22_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N26_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N29_loop _)) (N35_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `modTop` with `r − 1 ≥ d + s`: one subtraction of `D`. -/
theorem step_mod_sub (R : R6) (hr : 1 ≤ R.r) (hle : R.d + R.s ≤ R.r - 1) :
    RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] {R with r := R.r - 1 - (R.d + R.s), t := R.t + 1 + (R.d + R.s), s := R.d + R.s, d := 0} := by
  refine ((RAtPos.trans_left (((((N22_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N25_r _)).trans (N27_loop _)).trans (step_complete _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N31_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N38_p _))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `modTop` with `r − 1 < d + s`: `D ∤ P`; restore `d`, `t = P`. -/
theorem step_mod_under (R : R6) (hr : 1 ≤ R.r) (hlt : R.r - 1 < R.d + R.s) :
    RAtPos [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with r := 0, d := R.d + R.s, s := 0, t := R.t + R.r} := by
  refine ((RAtPos.trans_right (N22_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (((N25_r _).trans (N27_loop _)).trans (step_underflow _ (by first | assumption | (simp; done) | (simp; omega) | omega))))).cast ?_
  try simp only [R6.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.Legendre97.F97
