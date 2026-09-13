import BBRank.Legendre.Segments129


/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace BBRank.Legendre.F129

open Multi Multi.Framework

theorem RAt.cast {P R P' R' R''} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {P R P' R' R''} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


/-! ## Node lemmas as `RAt` -/

theorem N15_zero_p (R : R9) (h : R.fnd = 0) : RAtPos [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N15_zero R z h (by gap)⟩
theorem N15_zero_r (R : R9) (h : R.fnd = 0) : RAt [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 0, 1] R := (N15_zero_p R h).toRAt

theorem N8_p (R : R9) : RAtPos [1, 0, 1, 1] R [1, 0, 1, 1, 1] {R with cnt := R.cnt + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N8 R z (by gap)⟩
theorem N8_r (R : R9) : RAt [1, 0, 1, 1] R [1, 0, 1, 1, 1] {R with cnt := R.cnt + 1} := (N8_p R).toRAt

theorem N10_p (R : R9) : RAtPos [1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1] {R with cnt := R.cnt + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N10 R z (by gap)⟩
theorem N10_r (R : R9) : RAt [1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1] {R with cnt := R.cnt + 1} := (N10_p R).toRAt

theorem N12_zero_p (R : R9) (h : R.cnt = 0) : RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N12_zero R z h (by gap)⟩
theorem N12_zero_r (R : R9) (h : R.cnt = 0) : RAt [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1] R := (N12_zero_p R h).toRAt

theorem N12_pos_p (R : R9) (h : 1 ≤ R.cnt) : RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1] {R with cnt := R.cnt - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N12_pos R z h (by gap)⟩
theorem N12_pos_r (R : R9) (h : 1 ≤ R.cnt) : RAt [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1] {R with cnt := R.cnt - 1} := (N12_pos_p R h).toRAt

theorem N14_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] {R with p := R.p + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N14 R z (by gap)⟩
theorem N14_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1] {R with p := R.p + 1} := (N14_p R).toRAt

theorem N20_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N20 R z (by gap)⟩
theorem N20_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} := (N20_p R).toRAt

theorem N23_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N23 R z (by gap)⟩
theorem N23_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] {R with d := R.d + 1} := (N23_p R).toRAt

theorem N34_pos_p (R : R9) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N34_pos R z h (by gap)⟩
theorem N34_pos_r (R : R9) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] {R with c := R.c - 1} := (N34_pos_p R h).toRAt

theorem N36_pos_p (R : R9) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N36_pos R z h (by gap)⟩
theorem N36_pos_r (R : R9) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] {R with c := R.c - 1} := (N36_pos_p R h).toRAt

theorem N39_zero_p (R : R9) (h : R.c = 0) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N39_zero R z h (by gap)⟩
theorem N39_zero_r (R : R9) (h : R.c = 0) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R := (N39_zero_p R h).toRAt

theorem N42_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] {R with fnd := R.fnd + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N42 R z (by gap)⟩
theorem N42_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] {R with fnd := R.fnd + 1} := (N42_p R).toRAt

theorem N40_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N40 R z (by gap)⟩
theorem N40_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 1] {R with d := R.d + 1} := (N40_p R).toRAt

theorem N37_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N37 R z (by gap)⟩
theorem N37_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1] R := (N37_p R).toRAt

theorem N39_pos_p (R : R9) (h : 1 ≤ R.c) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] {R with c := R.c - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N39_pos R z h (by gap)⟩
theorem N39_pos_r (R : R9) (h : 1 ≤ R.c) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1] {R with c := R.c - 1} := (N39_pos_p R h).toRAt

theorem N49_zero_p (R : R9) (h : R.r = 0) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N49_zero R z h (by gap)⟩
theorem N49_zero_r (R : R9) (h : R.r = 0) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] R := (N49_zero_p R h).toRAt

theorem N56_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N56 R z (by gap)⟩
theorem N56_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] R := (N56_p R).toRAt

theorem N49_pos_p (R : R9) (h : 1 ≤ R.r) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with r := R.r - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N49_pos R z h (by gap)⟩
theorem N49_pos_r (R : R9) (h : 1 ≤ R.r) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] {R with r := R.r - 1} := (N49_pos_p R h).toRAt

theorem N51_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1] {R with r := R.r + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N51 R z (by gap)⟩
theorem N51_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1] {R with r := R.r + 1} := (N51_p R).toRAt

theorem N61_zero_p (R : R9) (h : R.fl = 0) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N61_zero R z h (by gap)⟩
theorem N61_zero_r (R : R9) (h : R.fl = 0) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R := (N61_zero_p R h).toRAt

theorem N64_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N64 R z (by gap)⟩
theorem N64_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] {R with d := R.d + 1} := (N64_p R).toRAt

theorem N69_pos_p (R : R9) (h : 1 ≤ R.d) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] {R with d := R.d - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N69_pos R z h (by gap)⟩
theorem N69_pos_r (R : R9) (h : 1 ≤ R.d) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] {R with d := R.d - 1} := (N69_pos_p R h).toRAt

theorem N72_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N72 R z (by gap)⟩
theorem N72_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R := (N72_p R).toRAt

theorem N61_pos_p (R : R9) (h : 1 ≤ R.fl) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N61_pos R z h (by gap)⟩
theorem N61_pos_r (R : R9) (h : 1 ≤ R.fl) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1] {R with fl := R.fl - 1} := (N61_pos_p R h).toRAt

theorem N68_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N68 R z (by gap)⟩
theorem N68_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R := (N68_p R).toRAt

theorem N71_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] {R with d := R.d + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N71 R z (by gap)⟩
theorem N71_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] {R with d := R.d + 1} := (N71_p R).toRAt

theorem N73_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N73 R z (by gap)⟩
theorem N73_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R := (N73_p R).toRAt

theorem N15_pos_p (R : R9) (h : 1 ≤ R.fnd) : RAtPos [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1] {R with fnd := R.fnd - 1} :=
  fun z hz => ⟨_, by gap, Nodes.N15_pos R z h (by gap)⟩
theorem N15_pos_r (R : R9) (h : 1 ≤ R.fnd) : RAt [1, 0, 1, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1] {R with fnd := R.fnd - 1} := (N15_pos_p R h).toRAt

theorem N22_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1] R :=
  fun z hz => ⟨_, by gap, Nodes.N22 R z (by gap)⟩
theorem N22_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 1, 0, 1] R := (N22_p R).toRAt

theorem N24_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with p := R.p + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N24 R z (by gap)⟩
theorem N24_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 1, 1] {R with p := R.p + 1} := (N24_p R).toRAt

theorem N26_p (R : R9) : RAtPos [1, 0, 1, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} :=
  fun z hz => ⟨_, by gap, Nodes.N26 R z (by gap)⟩
theorem N26_r (R : R9) : RAt [1, 0, 1, 1, 1, 1, 1, 1] R [1, 1] {R with n := R.n + 1} := (N26_p R).toRAt

theorem N29_p (R : R9) : RAtPos [1, 1] R [1] R :=
  fun z hz => ⟨_, by gap, Nodes.N29 R z (by gap)⟩
theorem N29_r (R : R9) : RAt [1, 1] R [1] R := (N29_p R).toRAt

/-! ## Steps -/

/-- `round_body` opening: `cnt := 2n + 2`. -/
theorem step_round (R : R9) (hs : R.s = 0)  :
    RAtPos [1] R [1, 0, 1, 1, 1, 1] {R with cnt := 2 * R.n + 2, s := 0} := by
  refine ((RAtPos.trans_left ((((N1_loop _).trans (N3_loop _)).trans (N5_loop _)).trans (N8_r _)) (N10_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `while cnt` exits: to the verdict. -/
theorem step_cand_end (R : R9) (hs : R.s = 0) (hc : R.cnt = 0) :
    RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 1] R := by
  refine ((N12_zero_p _ (by first | assumption | (simp; done) | (simp; omega) | omega))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- next candidate: `cnt −= 1; p += 1; d := 2; c := p − 2`. -/
theorem step_cand_next (R : R9) (hs : R.s = 0) (hc : 1 ≤ R.cnt) (hp : 1 ≤ R.p) :
    RAtPos [1, 0, 1, 1, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] {R with cnt := R.cnt - 1, p := R.p + 1, d := 2, c := R.p + 1 - 2, s := 0} := by
  refine ((RAtPos.trans_left (((((((((N12_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N14_r _)).trans (N16_loop _)).trans (N20_r _)).trans (N23_r _)).trans (N25_loop _)).trans (N28_loop _)).trans (N31_loop _)).trans (N34_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N36_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- no divisor left: `p` is prime, `fnd += 1`. -/
theorem step_div_prime (R : R9) (hs : R.s = 0) (hc : R.c = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1] {R with fnd := R.fnd + 1, d := R.d + 1} := by
  refine ((RAtPos.trans_left (((N39_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N42_r _)).trans (N40_r _)) (N37_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- try the next divisor: `c −= 1; r := p`. -/
theorem step_div_next (R : R9) (hs : R.s = 0) (hc : 1 ≤ R.c) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] {R with c := R.c - 1, r := R.p, s := 0} := by
  refine ((RAtPos.trans_right (N39_pos_p _ (by first | assumption | (simp; done) | (simp; omega) | omega)) (((N41_loop _).trans (N44_loop _)).trans (N46_loop _)))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `r = 0`: `d ∣ p`, composite; leave the divisor loop. -/
theorem step_mod_zero (R : R9) (hs : R.s = 0) (hr : R.r = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1] {R with c := 0, d := R.d + 1} := by
  refine ((RAtPos.trans_left ((((N49_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N52_loop _)).trans (N56_r _)).trans (N40_r _)) (N37_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `r ≥ d`: `r −= d`. -/
theorem step_mod_sub (R : R9) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrd : R.d ≤ R.r) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] {R with r := R.r - R.d, s := 0} := by
  refine ((RAtPos.trans_left (((((((N49_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N51_r _)).trans (N54_loop _)).trans (N58_loop _)).trans (N61_zero_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N64_r _)).trans (N69_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))) (N72_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- `0 < r < d`: `d ∤ p`; `d += 1`. -/
theorem step_mod_lt (R : R9) (hs : R.s = 0) (hr : 1 ≤ R.r) (hrd : R.r < R.d) (hfl : R.fl = 0) :
    RAtPos [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1] R [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1] {R with r := 0, d := R.d + 1, fl := 0, s := 0} := by
  refine ((RAtPos.trans_left ((((((((N49_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N51_r _)).trans (N54_loop _)).trans (N58_loop _)).trans (N61_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega))).trans (N63_loop _)).trans (N68_r _)).trans (N71_r _)) (N73_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

/-- primes were found: next round. -/
theorem step_verdict_go (R : R9) (hs : R.s = 0) (hf : 1 ≤ R.fnd) :
    RAtPos [1, 0, 1, 1, 1, 1, 1] R [1] {R with fnd := 0, p := R.p + 1, n := R.n + 1} := by
  refine ((RAtPos.trans_left (((((N15_pos_r _ (by first | assumption | (simp; done) | (simp; omega) | omega)).trans (N17_loop _)).trans (N22_r _)).trans (N24_r _)).trans (N26_r _)) (N29_p _))).cast ?_
  try simp only [R9.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)

end BBRank.Legendre.F129
