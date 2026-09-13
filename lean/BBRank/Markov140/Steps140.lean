import BBRank.Markov140.Segments140
import BBRank.Markov140.Hand140

/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.Markov140.F140

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N41_zero_p (R : R9) (h : R.g = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N41_zero R z h (by gap)⟩
theorem N41_zero_r (R : R9) (h : R.g = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R := (N41_zero_p R h).toRAt

theorem N46_zero_p (R : R9) (h : R.hr = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N46_zero R z h (by gap)⟩
theorem N46_zero_r (R : R9) (h : R.hr = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] R := (N46_zero_p R h).toRAt

theorem N3_p (R : R9) : RAtPos [1, 0, 1] R [1, 0, 1, 1] {R with hr := R.hr + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N3 R z (by gap)⟩
theorem N3_r (R : R9) : RAt [1, 0, 1] R [1, 0, 1, 1] {R with hr := R.hr + 1} := (N3_p R).toRAt

theorem N4_p (R : R9) : RAtPos [1, 0, 1, 1] R [1, 0, 1, 1, 1] {R with hr := R.hr + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N4 R z (by gap)⟩
theorem N4_r (R : R9) : RAt [1, 0, 1, 1] R [1, 0, 1, 1, 1] {R with hr := R.hr + 1} := (N4_p R).toRAt

theorem N14_pos_p (R : R9) (h : 1 ≤ R.d0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1] {R with d0 := R.d0 - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N14_pos R z h (by gap)⟩
theorem N14_pos_r (R : R9) (h : 1 ≤ R.d0) : RAt [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 0, 1] {R with d0 := R.d0 - 1} := (N14_pos_p R h).toRAt

theorem N16_pos_p (R : R9) (h : 1 ≤ R.d0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1] {R with d0 := R.d0 - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N16_pos R z h (by gap)⟩
theorem N16_pos_r (R : R9) (h : 1 ≤ R.d0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1] {R with d0 := R.d0 - 1} := (N16_pos_p R h).toRAt

theorem N21_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with z := R.z + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N21 R z (by gap)⟩
theorem N21_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with z := R.z + 1} := (N21_p R).toRAt

theorem N38_pos_p (R : R9) (h : 1 ≤ R.e) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with e := R.e - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N38_pos R z h (by gap)⟩
theorem N38_pos_r (R : R9) (h : 1 ≤ R.e) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with e := R.e - 1} := (N38_pos_p R h).toRAt

theorem N41_pos_p (R : R9) (h : 1 ≤ R.g) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] {R with g := R.g - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N41_pos R z h (by gap)⟩
theorem N41_pos_r (R : R9) (h : 1 ≤ R.g) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] {R with g := R.g - 1} := (N41_pos_p R h).toRAt

theorem N45_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N45 R z (by gap)⟩
theorem N45_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with d := R.d + 1} := (N45_p R).toRAt

theorem N49_zero_p (R : R9) (h : R.e = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N49_zero R z h (by gap)⟩
theorem N49_zero_r (R : R9) (h : R.e = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R := (N49_zero_p R h).toRAt

theorem N64_pos_p (R : R9) (h : 1 ≤ R.e) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] {R with e := R.e - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N64_pos R z h (by gap)⟩
theorem N64_pos_r (R : R9) (h : 1 ≤ R.e) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] {R with e := R.e - 1} := (N64_pos_p R h).toRAt

theorem N74_pos_p (R : R9) (h : 1 ≤ R.e) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] {R with e := R.e - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N74_pos R z h (by gap)⟩
theorem N74_pos_r (R : R9) (h : 1 ≤ R.e) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] {R with e := R.e - 1} := (N74_pos_p R h).toRAt

theorem N75_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N75 R z (by gap)⟩
theorem N75_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R := (N75_p R).toRAt

theorem N46_pos_p (R : R9) (h : 1 ≤ R.hr) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] {R with hr := R.hr - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N46_pos R z h (by gap)⟩
theorem N46_pos_r (R : R9) (h : 1 ≤ R.hr) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] {R with hr := R.hr - 1} := (N46_pos_p R h).toRAt

theorem N50_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N50 R z (by gap)⟩
theorem N50_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R := (N50_p R).toRAt

theorem N42_zero_p (R : R9) (h : R.c = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N42_zero R z h (by gap)⟩
theorem N42_zero_r (R : R9) (h : R.c = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] R := (N42_zero_p R h).toRAt

theorem N54_pos_p (R : R9) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N54_pos R z h (by gap)⟩
theorem N54_pos_r (R : R9) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] {R with c := R.c - 1} := (N54_pos_p R h).toRAt

theorem N60_pos_p (R : R9) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N60_pos R z h (by gap)⟩
theorem N60_pos_r (R : R9) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] {R with c := R.c - 1} := (N60_pos_p R h).toRAt

theorem N68_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N68 R z (by gap)⟩
theorem N68_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] R := (N68_p R).toRAt

/-! ## Steps -/

/-- `round_body` up to the x-loop: `hr := 2`, `c := e0 := 3z`, `d := d0 + 2z − 2` (moved), `z += 1`. -/
theorem step_round (R : R9) (hs : R.s = 0) (h14 : 1 ≤ R.d0 + 2 * R.z) (h16 : 1 ≤ R.d0 + 2 * R.z - 1) :
    RAtPos [1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with hr := 2, c := 3 * R.z, e0 := 3 * R.z, d0 := 0, d := R.d + (R.d0 + 2 * R.z - 2), z := R.z + 1, s := 0} := by
  refine ((RAtPos.trans_left ((((((((((N1_loop _).trans (N3_r _)).trans (N4_r _)).trans (N5_loop _)).trans (N7_loop _)).trans (N9_loop _)).trans (N11_loop _)).trans (N14_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N16_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N17_loop _)) (N21_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `x_body` up to the y block: `g := d` (moved), `e := e0 − 1`. -/
theorem step_xtop (R : R9) (hs : R.s = 0) (h38 : 1 ≤ R.e0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with g := R.g + R.d, d := 0, e := R.e0 - 1, s := 0} := by
  refine ((RAtPos.trans_left ((((N24_loop _).trans (N27_loop _)).trans (N31_loop _)).trans (N34_loop _)) (N38_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- one y iteration with `g ≥ e + 1`: `g −= e + 1; d += e + 1; e −= 2`. -/
theorem step_y_sub (R : R9) (hs : R.s = 0) (hg : 1 ≤ R.g) (hge : R.e ≤ R.g - 1) (he : 2 ≤ R.e) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with g := R.g - 1 - R.e, d := R.d + 1 + R.e, e := R.e - 2, s := 0} := by
  refine ((RAtPos.trans_left (((((((N41_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N45_r _)).trans (ystep_complete _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N49_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N56_loop _)).trans (N64_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N74_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N75_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- one y iteration with `g < e + 1`: the y block is left, `d` rebuilt. -/
theorem step_y_break (R : R9) (hs : R.s = 0) (hg : 1 ≤ R.g) (hlt : R.g - 1 < R.e) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] {R with g := 0, d := R.d + R.g, e := R.e - R.g, s := 0} := by
  refine ((RAtPos.trans_right (N41_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) ((N45_r _).trans (ystep_underflow _ (by first | assumption | (simp; done) | (simp; omega) | omega))))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- a hit with budget left: `hr −= 1`. -/
theorem step_y_hit (R : R9) (hs : R.s = 0) (hg : R.g = 0) (hhr : 1 ≤ R.hr) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] {R with hr := R.hr - 1} := by
  refine ((RAtPos.trans_left ((N41_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N46_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N50_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `x_step` with `d ≥ c`: `d −= c` (into `d0`); `c −= 2; e0 += 3z`, back to the x-loop top. -/
theorem step_x_cont (R : R9) (hs : R.s = 0) (hcd : R.c ≤ R.d) (hc2 : 2 ≤ R.c) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with d := R.d - R.c, d0 := R.d0 + R.c, c := R.c - 2, e0 := R.e0 + 3 * R.z, s := 0} := by
  refine ((RAtPos.trans_left (((((((xstep_complete _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N42_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N48_loop _)).trans (N54_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N60_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N61_loop _)).trans (N70_loop _)) (N68_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `x_step` with `d < c`: the round ends, `d` moved into `d0`. -/
theorem step_x_end (R : R9) (hs : R.s = 0) (hdc : R.d < R.c) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R [1] {R with d := 0, d0 := R.d0 + R.d, c := R.c - R.d - 1, s := 0} := by
  refine ((xstep_underflow_pos _ (by first | assumption | (simp; done) | (simp; omega) | omega))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.Markov140.F140
