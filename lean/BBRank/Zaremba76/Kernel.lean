import BBRank.Zaremba76.Copy

/-! The two mirrored division kernels. A phase erases dividend cells one per divisor cell while a single hole travels through the divisor block; every scan length and both tape contexts are symbolic, so the lemmas cover all block lengths. -/
namespace BBRank.Zaremba76
open Turing Multi
open M76 (machine)

/-! ### Blank padding -/

theorem mk_append_zeros (R : List Bit) (z : ℕ) :
    ListBlank.mk (R ++ zeros z) = ListBlank.mk R := by
  rw [← ListBlank.append_mk, zeros, blank_replicate, blank_append_nil]

theorem cfg_pad_right (q : State) (L R : List Bit) (z : ℕ) :
    cfg q L (R ++ zeros z) = cfg q L R := by
  simp only [cfg, Tape.mk₂, mk_append_zeros]

theorem lcfg_pad_right (q : State) (L R : List Bit) (z : ℕ) :
    lcfg q L (R ++ zeros z) = lcfg q L R := by
  simp only [lcfg, mk_append_zeros]

theorem cfg_pad_left (q : State) (L R : List Bit) (z : ℕ) :
    cfg q (L ++ zeros z) R = cfg q L R := by
  simp only [cfg, Tape.mk₂, mk_append_zeros]

@[simp] theorem ones_append' (a b : ℕ) : ones a ++ ones b = ones (a + b) :=
  (List.replicate_add a b (1 : Bit)).symm
@[simp] theorem zeros_append' (a b : ℕ) : zeros a ++ zeros b = zeros (a + b) :=
  (List.replicate_add a b (0 : Bit)).symm

/-! ### Left kernel: the dividend is the left work block -/

/-- Mid-sweep, left phase: `Lprefix` immediately left of the travelling hole. `i` divisor cells are processed, `s` remain right of the hole, `x` dividend cells remain, the gap is `m + 1`; `L` is the quota and input. -/
def Lsw (L : List Bit) (m x i s : ℕ) (R : List Bit) : Multi.Cfg 76 2 :=
  lcfg 27 (ones i ++ 0 :: (ones x ++ (zeros (m + 1) ++ L))) (0 :: (ones s ++ 0 :: R))

/-- One divisor cell: erase the leftmost dividend cell, fill the hole, and mark the next divisor cell. -/
theorem lsweep_step (L : List Bit) (m x i s : ℕ) (R : List Bit) :
    Goes (Lsw L m (x + 2) i (s + 1) R) (Lsw L (m + 1) (x + 1) (i + 1) s R) := by
  unfold Lsw
  refine (scanL 27 1 (by row76) i _ _).trans machine ?_
  lstep76 1 0
  refine (scanL 1 1 (by row76) (x + 2) _ _).trans machine ?_
  change Goes (lcfg 1 (0 :: (zeros m ++ L)) (1 :: (ones (x + 1) ++ 0 :: (ones i ++ 0 :: (ones (s + 1) ++ 0 :: R))))) _
  rstep76 28 0
  rstep76 29 0
  change Goes (cfg 29 (0 :: 0 :: (zeros m ++ L)) (1 :: (ones x ++ 0 :: (ones i ++ 0 :: (ones (s + 1) ++ 0 :: R))))) _
  rstep76 30 1
  refine (scanR 30 1 (by row76) x _ _).trans machine ?_
  rstep76 31 0
  refine (scanR 31 1 (by row76) i _ _).trans machine ?_
  change Goes (cfg 31 (ones i ++ 0 :: (ones x ++ 1 :: 0 :: 0 :: (zeros m ++ L))) (0 :: (1 :: (ones s ++ 0 :: R)))) _
  rstep76 26 1
  change Goes (lcfg 26 (1 :: 1 :: (ones i ++ 0 :: (ones x ++ 1 :: 0 :: 0 :: (zeros m ++ L)))) (ones s ++ 0 :: R)) _
  lstep76 27 0
  simp only [ones_cons]
  done76

/-- `n` consecutive divisor cells. -/
theorem lsweep_run (n : ℕ) : ∀ (L : List Bit) (m x i s : ℕ) (R : List Bit),
    Goes (Lsw L m (x + n + 1) i (s + n) R) (Lsw L (m + n) (x + 1) (i + n) s R) := by
  induction n with
  | zero => intro L m x i s R; exact ReachesM.refl machine _
  | succ n ih =>
    intro L m x i s R
    have h1 := lsweep_step L m (x + n) i (s + n) R
    have h2 := ih L (m + 1) x (i + 1) s R
    have h := h1.trans machine h2
    rw [show m + 1 + n = m + (n + 1) by omega, show i + 1 + n = i + (n + 1) by omega] at h
    exact h

/-- The last divisor cell of a complete traversal: the dividend stays positive, and `Lnext` reads the blank after the divisor block. Ends in `FullLCheckQ` on the penultimate quota cell. -/
theorem lsweep_full_end (k : ℕ) (I : List Bit) (m x i : ℕ) (R : List Bit) :
    Goes (Lsw (ones (k + 1) ++ I) m (x + 2) i 0 R)
      (lcfg 49 (ones k ++ I) (1 :: (zeros (m + 2) ++ (ones (x + 1) ++ 0 :: (ones (i + 1) ++ 0 :: R))))) := by
  unfold Lsw
  refine (scanL 27 1 (by row76) i _ _).trans machine ?_
  lstep76 1 0
  refine (scanL 1 1 (by row76) (x + 2) _ _).trans machine ?_
  change Goes (lcfg 1 (0 :: (zeros m ++ (ones (k + 1) ++ I))) (1 :: (ones (x + 1) ++ 0 :: (ones i ++ 0 :: 0 :: R)))) _
  rstep76 28 0
  rstep76 29 0
  change Goes (cfg 29 (0 :: 0 :: (zeros m ++ (ones (k + 1) ++ I))) (1 :: (ones x ++ 0 :: (ones i ++ 0 :: 0 :: R)))) _
  rstep76 30 1
  refine (scanR 30 1 (by row76) x _ _).trans machine ?_
  rstep76 31 0
  refine (scanR 31 1 (by row76) i _ _).trans machine ?_
  rstep76 26 1
  change Goes (lcfg 26 (0 :: 1 :: (ones i ++ 0 :: (ones x ++ 1 :: 0 :: 0 :: (zeros m ++ (ones (k + 1) ++ I))))) R) _
  lstep76 46 0
  change Goes (lcfg 46 (ones (i + 1) ++ 0 :: (ones x ++ 1 :: 0 :: 0 :: (zeros m ++ (ones (k + 1) ++ I)))) (0 :: R)) _
  refine (scanL 46 1 (by row76) (i + 1) _ _).trans machine ?_
  lstep76 47 0
  simp only [ones_cons]
  refine (scanL 47 1 (by row76) (x + 1) _ _).trans machine ?_
  change Goes (lcfg 47 (0 :: 0 :: (zeros m ++ (ones (k + 1) ++ I))) (ones (x + 1) ++ 0 :: (ones (i + 1) ++ 0 :: R))) _
  lstep76 48 0
  change Goes (lcfg 48 (zeros (m + 1) ++ (ones (k + 1) ++ I)) (0 :: (ones (x + 1) ++ 0 :: (ones (i + 1) ++ 0 :: R)))) _
  refine (scanL 48 0 (by row76) (m + 1) _ _).trans machine ?_
  change Goes (lcfg 48 (1 :: (ones k ++ I)) (zeros (m + 1) ++ 0 :: (ones (x + 1) ++ 0 :: (ones (i + 1) ++ 0 :: R)))) _
  lstep76 49 1
  simp only [zeros_cons]
  done76

/-- Spending one quota cell after a complete traversal, returning to `Lmark` on the first divisor cell. -/
theorem full_l_spend (k : ℕ) (I : List Bit) (g x i : ℕ) (R : List Bit) :
    Goes (lcfg 49 (ones (k + 1) ++ I) (1 :: (zeros g ++ (ones (x + 1) ++ 0 :: (ones i ++ 0 :: R)))))
      (cfg 60 (0 :: (ones (x + 1) ++ (zeros (g + 1) ++ (ones (k + 1) ++ I)))) (ones i ++ 0 :: R)) := by
  change Goes (lcfg 49 (1 :: (ones k ++ I)) _) _
  rstep76 5 1
  rstep76 50 0
  refine (scanR 50 0 (by row76) g _ _).trans machine ?_
  change Goes (cfg 50 (zeros g ++ 0 :: 1 :: (ones k ++ I)) (1 :: (ones x ++ 0 :: (ones i ++ 0 :: R)))) _
  rstep76 51 1
  refine (scanR 51 1 (by row76) x _ _).trans machine ?_
  rstep76 60 0
  simp only [ones_cons, zeros_cons]
  done76

/-- The last divisor cell of a split: the dividend is exhausted, the old separator is filled, and `Lsplit` lands on the first unprocessed divisor cell. -/
theorem lsweep_split_end (L : List Bit) (m i s : ℕ) (R : List Bit) :
    Goes (Lsw L m 1 i s R) (cfg 33 (0 :: (ones (i + 1) ++ (zeros (m + 2) ++ L))) (ones s ++ 0 :: R)) := by
  unfold Lsw
  refine (scanL 27 1 (by row76) i _ _).trans machine ?_
  lstep76 1 0
  change Goes (lcfg 1 (1 :: 0 :: (zeros m ++ L)) (0 :: (ones i ++ 0 :: (ones s ++ 0 :: R)))) _
  lstep76 1 1
  rstep76 28 0
  rstep76 29 0
  rstep76 32 1
  refine (scanR 32 1 (by row76) i _ _).trans machine ?_
  rstep76 33 0
  simp only [ones_cons]
  done76

/-! ### Right kernel: the dividend is the right work block -/

/-- Mid-sweep, right phase: `Rprefix` immediately right of the travelling hole. `j` divisor (left-block) cells remain left of the hole, `i` are processed right of it, `t` dividend (right-block) cells remain; the gap is `m + 1`. -/
def Rsw (L : List Bit) (m j i t : ℕ) (R : List Bit) : Multi.Cfg 76 2 :=
  cfg 37 (0 :: (ones j ++ (zeros (m + 1) ++ L))) (ones i ++ 0 :: (ones t ++ 0 :: R))

theorem rsweep_step (L : List Bit) (m j i t : ℕ) (R : List Bit) :
    Goes (Rsw L m (j + 1) i (t + 2) R) (Rsw L m j (i + 1) (t + 1) (0 :: R)) := by
  unfold Rsw
  refine (scanR 37 1 (by row76) i _ _).trans machine ?_
  rstep76 38 0
  refine (scanR 38 1 (by row76) (t + 2) _ _).trans machine ?_
  change Goes (lcfg 38 (0 :: 1 :: (ones (t + 1) ++ 0 :: (ones i ++ 0 :: (ones (j + 1) ++ (zeros (m + 1) ++ L))))) R) _
  lstep76 4 0
  lstep76 39 0
  change Goes (lcfg 39 (1 :: (ones t ++ 0 :: (ones i ++ 0 :: (ones (j + 1) ++ (zeros (m + 1) ++ L))))) (0 :: 0 :: R)) _
  lstep76 40 1
  refine (scanL 40 1 (by row76) t _ _).trans machine ?_
  lstep76 41 0
  refine (scanL 41 1 (by row76) i _ _).trans machine ?_
  change Goes (lcfg 41 (0 :: 1 :: (ones j ++ (zeros (m + 1) ++ L))) (ones i ++ 0 :: (ones t ++ 1 :: 0 :: 0 :: R))) _
  lstep76 36 1
  rstep76 37 0
  simp only [ones_cons]
  done76

theorem rsweep_run (n : ℕ) : ∀ (L : List Bit) (m j i t : ℕ) (R : List Bit),
    Goes (Rsw L m (j + n) i (t + n + 1) R) (Rsw L m j (i + n) (t + 1) (zeros n ++ R)) := by
  induction n with
  | zero => intro L m j i t R; exact ReachesM.refl machine _
  | succ n ih =>
    intro L m j i t R
    have h1 := rsweep_step L m (j + n) i (t + n) R
    have h2 := ih L m j (i + 1) t (0 :: R)
    have h := h1.trans machine h2
    rw [show i + 1 + n = i + (n + 1) by omega, zeros_cons] at h
    exact h

/-- The last left-block cell of a complete right traversal: `Rmark` reads the gap and `FullRCheckQ` lands on the penultimate quota cell. -/
theorem rsweep_full_end (k : ℕ) (I : List Bit) (m i t : ℕ) (R : List Bit) :
    Goes (Rsw (ones (k + 1) ++ I) m 0 i (t + 2) R)
      (lcfg 53 (ones k ++ I) (1 :: (zeros (m + 1) ++ (ones (i + 1) ++ 0 :: (ones (t + 1) ++ 0 :: 0 :: R))))) := by
  unfold Rsw
  refine (scanR 37 1 (by row76) i _ _).trans machine ?_
  rstep76 38 0
  refine (scanR 38 1 (by row76) (t + 2) _ _).trans machine ?_
  change Goes (lcfg 38 (0 :: 1 :: (ones (t + 1) ++ 0 :: (ones i ++ 0 :: (0 :: (zeros m ++ (ones (k + 1) ++ I)))))) R) _
  lstep76 4 0
  lstep76 39 0
  change Goes (lcfg 39 (1 :: (ones t ++ 0 :: (ones i ++ 0 :: (0 :: (zeros m ++ (ones (k + 1) ++ I)))))) (0 :: 0 :: R)) _
  lstep76 40 1
  refine (scanL 40 1 (by row76) t _ _).trans machine ?_
  lstep76 41 0
  refine (scanL 41 1 (by row76) i _ _).trans machine ?_
  lstep76 36 1
  lstep76 52 0
  refine (scanL 52 0 (by row76) m _ _).trans machine ?_
  change Goes (lcfg 52 (1 :: (ones k ++ I)) (zeros m ++ 0 :: 1 :: (ones i ++ 0 :: (ones t ++ 1 :: 0 :: 0 :: R)))) _
  lstep76 53 1
  simp only [ones_cons, zeros_cons]
  done76

/-- Spending one quota cell after a complete right traversal, returning to `Rmark` on the last left-block cell. -/
theorem full_r_spend (k : ℕ) (I : List Bit) (g i t : ℕ) (R : List Bit) :
    Goes (lcfg 53 (ones (k + 1) ++ I) (1 :: (zeros g ++ (ones (i + 1) ++ 0 :: (ones t ++ 0 :: R)))))
      (lcfg 36 (ones (i + 1) ++ (zeros (g + 1) ++ (ones (k + 1) ++ I))) (0 :: (ones t ++ 0 :: R))) := by
  change Goes (lcfg 53 (1 :: (ones k ++ I)) _) _
  rstep76 6 1
  rstep76 54 0
  refine (scanR 54 0 (by row76) g _ _).trans machine ?_
  change Goes (cfg 54 (zeros g ++ 0 :: 1 :: (ones k ++ I)) (1 :: (ones i ++ 0 :: (ones t ++ 0 :: R)))) _
  rstep76 55 1
  refine (scanR 55 1 (by row76) i _ _).trans machine ?_
  change Goes (lcfg 55 (0 :: (ones i ++ 1 :: (zeros g ++ 0 :: 1 :: (ones k ++ I)))) (ones t ++ 0 :: R)) _
  lstep76 36 0
  simp only [ones_cons, zeros_cons]
  done76

/-- The last right-block cell of a right split: `Rcheck` reads the separator, `Rfinish` fills the hole, and `Rsplit` lands on the separator. -/
theorem rsweep_split_end (L : List Bit) (m j i : ℕ) (R : List Bit) :
    Goes (Rsw L m j i 1 R) (lcfg 43 (ones j ++ (zeros (m + 1) ++ L)) (0 :: (ones (i + 1) ++ 0 :: 0 :: R))) := by
  unfold Rsw
  refine (scanR 37 1 (by row76) i _ _).trans machine ?_
  rstep76 38 0
  change Goes (cfg 38 (0 :: (ones i ++ 0 :: (ones j ++ (zeros (m + 1) ++ L)))) (1 :: 0 :: R)) _
  rstep76 38 1
  change Goes (lcfg 38 (0 :: 1 :: 0 :: (ones i ++ 0 :: (ones j ++ (zeros (m + 1) ++ L)))) R) _
  lstep76 4 0
  lstep76 39 0
  lstep76 42 1
  refine (scanL 42 1 (by row76) i _ _).trans machine ?_
  lstep76 43 0
  simp only [ones_cons]
  done76

/-! ### Phases: from the mark state to the next mark state, a quota failure, or a split -/

/-- `Lcfg` with an explicit right context after the divisor block. -/
def LcfgR (a b k m x y : ℕ) (R : List Bit) : Multi.Cfg 76 2 :=
  cfg 60 (0 :: (ones x ++ (zeros m ++ (ones k ++ inp a b)))) (ones y ++ 0 :: R)
/-- `Rcfg` with an explicit right context after the right work block. -/
def RcfgR (a b k m x y : ℕ) (R : List Bit) : Multi.Cfg 76 2 :=
  lcfg 36 (ones x ++ (zeros m ++ (ones k ++ inp a b))) (0 :: (ones y ++ 0 :: R))

theorem LcfgR_zeros (a b k m x y z : ℕ) : LcfgR a b k m x y (zeros z) = Lcfg a b k m x y := by
  unfold LcfgR Lcfg
  exact cfg_pad_right 60 _ (ones y) (z + 1)

theorem RcfgR_zeros (a b k m x y z : ℕ) : RcfgR a b k m x y (zeros z) = Rcfg a b k m x y := by
  unfold RcfgR Rcfg
  exact lcfg_pad_right 36 _ (0 :: ones y) (z + 1)

/-- `Lsplit` on the first unprocessed divisor cell: layout `L 0^G 1^r 0 1^s`. -/
def LsplitCfg (L : List Bit) (G r s : ℕ) (R : List Bit) : Multi.Cfg 76 2 :=
  cfg 33 (0 :: (ones r ++ (zeros G ++ L))) (ones s ++ 0 :: R)
/-- `Rsplit` on the work separator: layout `L 0^G 1^j 0 1^r`. -/
def RsplitCfg (L : List Bit) (G j r : ℕ) (R : List Bit) : Multi.Cfg 76 2 :=
  lcfg 43 (ones j ++ (zeros G ++ L)) (0 :: (ones r ++ 0 :: R))

/-- Left full traversal with quota to spend: `x = d + y + 2 > y + 1`. -/
theorem left_full (a b k m d y : ℕ) (R : List Bit) :
    Goes (LcfgR a b (k + 2) (m + 1) (d + y + 2) (y + 1) R)
      (LcfgR a b (k + 1) (m + y + 3) (d + 1) (y + 1) R) := by
  unfold LcfgR
  change Goes (lcfg 60 (1 :: 0 :: (ones (d + y + 2) ++ (zeros (m + 1) ++ (ones (k + 2) ++ inp a b)))) (ones y ++ 0 :: R)) _
  lstep76 27 0
  have h1 := lsweep_run y (ones (k + 2) ++ inp a b) m (d + 1) 0 0 R
  have h2 := lsweep_full_end (k + 1) (inp a b) (m + y) d y R
  have h3 := full_l_spend k (inp a b) (m + y + 2) d (y + 1) R
  simp only [Nat.zero_add] at h1
  rw [show d + 1 + y + 1 = d + y + 2 by omega] at h1
  exact h1.trans machine (h2.trans machine h3)

/-- Left full traversal on the last quota cell: `FailAtQ` on that cell, two work blocks intact. -/
theorem left_full_fail (a b m d y : ℕ) (R : List Bit) :
    Goes (LcfgR a b 1 (m + 1) (d + y + 2) (y + 1) R)
      (cfg 7 (inp a b) (1 :: (zeros (m + y + 2) ++ (ones (d + 1) ++ 0 :: (ones (y + 1) ++ 0 :: R))))) := by
  unfold LcfgR
  change Goes (lcfg 60 (1 :: 0 :: (ones (d + y + 2) ++ (zeros (m + 1) ++ (ones 1 ++ inp a b)))) (ones y ++ 0 :: R)) _
  lstep76 27 0
  have h1 := lsweep_run y (ones 1 ++ inp a b) m (d + 1) 0 0 R
  have h2 := lsweep_full_end 0 (inp a b) (m + y) d y R
  simp only [Nat.zero_add] at h1
  rw [show d + 1 + y + 1 = d + y + 2 by omega] at h1
  refine (h1.trans machine h2).trans machine ?_
  change Goes (lcfg 49 (0 :: (ones b ++ 0 :: ones a)) (1 :: (zeros (m + y + 2) ++ (ones (d + 1) ++ 0 :: (ones (y + 1) ++ 0 :: R))))) _
  rstep76 7 0
  done76

/-- Left split: `x = d + 1 ≤ y = d + s + 1`; the result is `L 0^(m+d+2) 1^(d+1) 0 1^s`. -/
theorem left_split (a b k m d s : ℕ) (R : List Bit) :
    Goes (LcfgR a b k (m + 1) (d + 1) (d + s + 1) R)
      (LsplitCfg (ones k ++ inp a b) (m + d + 2) (d + 1) s R) := by
  unfold LcfgR LsplitCfg
  change Goes (lcfg 60 (1 :: 0 :: (ones (d + 1) ++ (zeros (m + 1) ++ (ones k ++ inp a b)))) (ones (d + s) ++ 0 :: R)) _
  lstep76 27 0
  have h1 := lsweep_run d (ones k ++ inp a b) m 0 0 s R
  have h2 := lsweep_split_end (ones k ++ inp a b) (m + d) d s R
  simp only [Nat.zero_add] at h1
  rw [show s + d = d + s by omega] at h1
  exact h1.trans machine h2

/-- Right full traversal with quota to spend: `y = j + t + 2 > x = j + 1`. -/
theorem right_full (a b k m j t : ℕ) (R : List Bit) :
    Goes (RcfgR a b (k + 2) (m + 1) (j + 1) (j + t + 2) R)
      (RcfgR a b (k + 1) (m + 2) (j + 1) (t + 1) (zeros (j + 1) ++ R)) := by
  unfold RcfgR
  change Goes (lcfg 36 (1 :: (ones j ++ (zeros (m + 1) ++ (ones (k + 2) ++ inp a b)))) (0 :: (ones (j + t + 2) ++ 0 :: R))) _
  rstep76 37 0
  have h1 := rsweep_run j (ones (k + 2) ++ inp a b) m 0 0 (t + 1) R
  have h2 := rsweep_full_end (k + 1) (inp a b) m j t (zeros j ++ R)
  have h3 := full_r_spend k (inp a b) (m + 1) j (t + 1) (0 :: (zeros j ++ R))
  simp only [Nat.zero_add] at h1
  rw [show t + 1 + j + 1 = j + t + 2 by omega] at h1
  exact (h1.trans machine h2).trans machine h3

/-- Right full traversal on the last quota cell. -/
theorem right_full_fail (a b m j t : ℕ) (R : List Bit) :
    Goes (RcfgR a b 1 (m + 1) (j + 1) (j + t + 2) R)
      (cfg 7 (inp a b) (1 :: (zeros (m + 1) ++ (ones (j + 1) ++ 0 :: (ones (t + 1) ++ 0 :: (zeros (j + 1) ++ R)))))) := by
  unfold RcfgR
  change Goes (lcfg 36 (1 :: (ones j ++ (zeros (m + 1) ++ (ones 1 ++ inp a b)))) (0 :: (ones (j + t + 2) ++ 0 :: R))) _
  rstep76 37 0
  have h1 := rsweep_run j (ones 1 ++ inp a b) m 0 0 (t + 1) R
  have h2 := rsweep_full_end 0 (inp a b) m j t (zeros j ++ R)
  simp only [Nat.zero_add] at h1
  rw [show t + 1 + j + 1 = j + t + 2 by omega] at h1
  refine (h1.trans machine h2).trans machine ?_
  change Goes (lcfg 53 (0 :: (ones b ++ 0 :: ones a)) (1 :: (zeros (m + 1) ++ (ones (j + 1) ++ 0 :: (ones (t + 1) ++ 0 :: 0 :: (zeros j ++ R)))))) _
  rstep76 7 0
  done76

/-- Right split: `y = t + 1 ≤ x = j + t + 1`; the result is `L 0^(m+1) 1^j 0 1^(t+1)`. -/
theorem right_split (a b k m j t : ℕ) (R : List Bit) :
    Goes (RcfgR a b k (m + 1) (j + t + 1) (t + 1) R)
      (RsplitCfg (ones k ++ inp a b) (m + 1) j (t + 1) (zeros (t + 1) ++ R)) := by
  unfold RcfgR RsplitCfg
  change Goes (lcfg 36 (1 :: (ones (j + t) ++ (zeros (m + 1) ++ (ones k ++ inp a b)))) (0 :: (ones (t + 1) ++ 0 :: R))) _
  rstep76 37 0
  have h1 := rsweep_run t (ones k ++ inp a b) m j 0 0 R
  have h2 := rsweep_split_end (ones k ++ inp a b) m j t (zeros t ++ R)
  simp only [Nat.zero_add] at h1
  exact h1.trans machine h2

end BBRank.Zaremba76
