import BBRank.Markov.Segments156


/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.Markov.F156

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N61_zero_p (R : R10) (h : R.g = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N61_zero R z h (by gap)⟩
theorem N61_zero_r (R : R10) (h : R.g = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R := (N61_zero_p R h).toRAt

theorem N65_zero_p (R : R10) (h : R.hr = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N65_zero R z h (by gap)⟩
theorem N65_zero_r (R : R10) (h : R.hr = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1] R := (N65_zero_p R h).toRAt

theorem N15_pos_p (R : R10) (h : 1 ≤ R.d0) : RAtPos [1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 0, 1] {R with d0 := R.d0 - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N15_pos R z h (by gap)⟩
theorem N15_pos_r (R : R10) (h : 1 ≤ R.d0) : RAt [1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 0, 1] {R with d0 := R.d0 - 1} := (N15_pos_p R h).toRAt

theorem N18_pos_p (R : R10) (h : 1 ≤ R.d0) : RAtPos [1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1] {R with d0 := R.d0 - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N18_pos R z h (by gap)⟩
theorem N18_pos_r (R : R10) (h : 1 ≤ R.d0) : RAt [1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1] {R with d0 := R.d0 - 1} := (N18_pos_p R h).toRAt

theorem N24_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with hr := R.hr + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N24 R z (by gap)⟩
theorem N24_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with hr := R.hr + 1} := (N24_p R).toRAt

theorem N26_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1] {R with hr := R.hr + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N26 R z (by gap)⟩
theorem N26_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1] {R with hr := R.hr + 1} := (N26_p R).toRAt

theorem N41_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with e0 := R.e0 + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N41 R z (by gap)⟩
theorem N41_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with e0 := R.e0 + 1} := (N41_p R).toRAt

theorem N43_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with z := R.z + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N43 R z (by gap)⟩
theorem N43_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with z := R.z + 1} := (N43_p R).toRAt

theorem N59_pos_p (R : R10) (h : 1 ≤ R.e) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with e := R.e - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N59_pos R z h (by gap)⟩
theorem N59_pos_r (R : R10) (h : 1 ≤ R.e) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with e := R.e - 1} := (N59_pos_p R h).toRAt

theorem N61_pos_p (R : R10) (h : 1 ≤ R.g) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] {R with g := R.g - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N61_pos R z h (by gap)⟩
theorem N61_pos_r (R : R10) (h : 1 ≤ R.g) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] {R with g := R.g - 1} := (N61_pos_p R h).toRAt

theorem N64_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with g := R.g + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N64 R z (by gap)⟩
theorem N64_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1] {R with g := R.g + 1} := (N64_p R).toRAt

theorem N81_zero_p (R : R10) (h : R.f = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N81_zero R z h (by gap)⟩
theorem N81_zero_r (R : R10) (h : R.f = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] R := (N81_zero_p R h).toRAt

theorem N90_pos_p (R : R10) (h : 1 ≤ R.e) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] {R with e := R.e - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N90_pos R z h (by gap)⟩
theorem N90_pos_r (R : R10) (h : 1 ≤ R.e) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] {R with e := R.e - 1} := (N90_pos_p R h).toRAt

theorem N99_pos_p (R : R10) (h : 1 ≤ R.e) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] {R with e := R.e - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N99_pos R z h (by gap)⟩
theorem N99_pos_r (R : R10) (h : 1 ≤ R.e) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] {R with e := R.e - 1} := (N99_pos_p R h).toRAt

theorem N100_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N100 R z (by gap)⟩
theorem N100_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R := (N100_p R).toRAt

theorem N81_pos_p (R : R10) (h : 1 ≤ R.f) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with f := R.f - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N81_pos R z h (by gap)⟩
theorem N81_pos_r (R : R10) (h : 1 ≤ R.f) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with f := R.f - 1} := (N81_pos_p R h).toRAt

theorem N98_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N98 R z (by gap)⟩
theorem N98_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R := (N98_p R).toRAt

theorem N65_pos_p (R : R10) (h : 1 ≤ R.hr) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] {R with hr := R.hr - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N65_pos R z h (by gap)⟩
theorem N65_pos_r (R : R10) (h : 1 ≤ R.hr) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] {R with hr := R.hr - 1} := (N65_pos_p R h).toRAt

theorem N69_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N69 R z (by gap)⟩
theorem N69_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R := (N69_p R).toRAt

theorem N73_zero_p (R : R10) (h : R.f = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N73_zero R z h (by gap)⟩
theorem N73_zero_r (R : R10) (h : R.f = 0) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R := (N73_zero_p R h).toRAt

theorem N78_pos_p (R : R10) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N78_pos R z h (by gap)⟩
theorem N78_pos_r (R : R10) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] {R with c := R.c - 1} := (N78_pos_p R h).toRAt

theorem N86_pos_p (R : R10) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N86_pos R z h (by gap)⟩
theorem N86_pos_r (R : R10) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] {R with c := R.c - 1} := (N86_pos_p R h).toRAt

theorem N92_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N92 R z (by gap)⟩
theorem N92_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R := (N92_p R).toRAt

theorem N73_pos_p (R : R10) (h : 1 ≤ R.f) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1] {R with f := R.f - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N73_pos R z h (by gap)⟩
theorem N73_pos_r (R : R10) (h : 1 ≤ R.f) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1] {R with f := R.f - 1} := (N73_pos_p R h).toRAt

theorem N85_p (R : R10) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] R [1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N85 R z (by gap)⟩
theorem N85_r (R : R10) : RAt [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] R [1, 1] R := (N85_p R).toRAt

theorem N22_p (R : R10) : RAtPos [1, 1] R [1] R :=
  fun z hz => ⟨_, by gap, Nodes.N22 R z (by gap)⟩
theorem N22_r (R : R10) : RAt [1, 1] R [1] R := (N22_p R).toRAt

/-! ## Steps -/

/-- `round_body` up to the x-loop: the round bookkeeping. -/
theorem step_round (R : R10) (hs : R.s = 0) (h15 : 1 ≤ R.d0 + 2 * R.z) (h18 : 1 ≤ R.d0 + 2 * R.z - 1) :
    RAtPos [1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with z := R.z + 1, c := 3 * R.z, d0 := R.d0 + 2 * R.z - 2, hr := 2, d := R.d + (R.d0 + 2 * R.z - 2), e0 := 3 * R.z + 1, s := 0} := by
  refine ((RAtPos.trans_left ((((((((((((((((N1_loop _).trans (N3_loop _)).trans (N5_loop _)).trans (N8_loop _)).trans (N11_loop _)).trans (N15_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N18_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N19_loop _)).trans (N24_r _)).trans (N26_r _)).trans (N27_loop _)).trans (N29_loop _)).trans (N32_loop _)).trans (N35_loop _)).trans (N38_loop _)).trans (N41_r _)) (N43_p _))).cast ?_
  try simp only [R10.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `x_body` up to the y block: `g := d`, `e := e0 − 1`. -/
theorem step_xtop (R : R10) (hs : R.s = 0) (h59 : 1 ≤ R.e0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with g := R.g + R.d, e := R.e0 - 1, s := 0} := by
  refine ((RAtPos.trans_left (((((N45_loop _).trans (N47_loop _)).trans (N50_loop _)).trans (N53_loop _)).trans (N56_loop _)) (N59_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)))).cast ?_
  try simp only [R10.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- one y iteration with `g ≥ e`: `g −= e; e −= 2`. -/
theorem step_y_sub (R : R10) (hs : R.s = 0) (hg : 1 ≤ R.g) (hge : R.e ≤ R.g) (he : 2 ≤ R.e) (hf : R.f = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] {R with g := R.g - R.e, e := R.e - 2, s := 0} := by
  refine ((RAtPos.trans_left (((((((N61_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N64_r _)).trans (N68_loop _)).trans (N75_loop _)).trans (N81_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N90_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N99_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N100_p _))).cast ?_
  try simp only [R10.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- one y iteration with `g < e`: the y block is left. -/
theorem step_y_break (R : R10) (hs : R.s = 0) (hg : 1 ≤ R.g) (hlt : R.g < R.e) (hf : R.f = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] {R with g := 0, s := 0, f := 0} := by
  refine ((RAtPos.trans_left ((((((N61_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N64_r _)).trans (N68_loop _)).trans (N75_loop _)).trans (N81_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N89_loop _)) (N98_p _))).cast ?_
  try simp only [R10.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- a hit with budget left: `hr −= 1`. -/
theorem step_y_hit (R : R10) (hs : R.s = 0) (hg : R.g = 0) (hhr : 1 ≤ R.hr) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] {R with hr := R.hr - 1} := by
  refine ((RAtPos.trans_left ((N61_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N65_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N69_p _))).cast ?_
  try simp only [R10.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `x_step` with `d ≥ c`: `d −= c; c −= 2; e0 += 3z`, back to the x-loop top. -/
theorem step_x_cont (R : R10) (hs : R.s = 0) (hdc : R.c ≤ R.d) (hc2 : 2 ≤ R.c) (hf : R.f = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] {R with d := R.d - R.c, c := R.c - 2, e0 := R.e0 + 3 * R.z, s := 0} := by
  refine ((RAtPos.trans_left (((((((N62_loop _).trans (N67_loop _)).trans (N73_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N78_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N86_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N87_loop _)).trans (N94_loop _)) (N92_p _))).cast ?_
  try simp only [R10.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `x_step` with `d < c`: the round ends. -/
theorem step_x_end (R : R10) (hs : R.s = 0) (hdc : R.d < R.c) (hf : R.f = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] R [1] {R with d := 0, f := 0, s := 0} := by
  refine ((RAtPos.trans_left (((((N62_loop _).trans (N67_loop _)).trans (N73_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N77_loop _)).trans (N85_r _)) (N22_p _))).cast ?_
  try simp only [R10.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.Markov.F156
