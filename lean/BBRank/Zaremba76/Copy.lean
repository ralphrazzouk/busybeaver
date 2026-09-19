import BBRank.Zaremba76.Tape

/-! The shared travelling-hole copy loop: one four-separator visit per source cell, the source restored, and the `CopyEnd` overlay used for both the first `b` cell and the marked quota cell. -/
namespace BBRank.Zaremba76
open Turing Multi
open M76 (machine)

/-- The input blocks as seen leftwards from the first quota cell: separator, `b` block, separator, `a` block. -/
def inp (a b : ℕ) : List Bit := 0 :: (ones b ++ 0 :: ones a)

/-- Candidate layout `1^a 0 1^b 0 0 1^4`, head on the first cell of `a`, state `Copy`. -/
def candCfg (a b : ℕ) : Multi.Cfg 76 2 :=
  cfg 13 [] (ones a ++ 0 :: (ones b ++ 0 :: 0 :: ones 4))

/-- Left-phase entry: `Lmark` on the first cell of the right work block `y`; quota `1^k`, then `m ≥ 1` zeros, then the left work block `x`. -/
def Lcfg (a b k m x y : ℕ) : Multi.Cfg 76 2 :=
  cfg 60 (0 :: (ones x ++ (zeros m ++ (ones k ++ inp a b)))) (ones y)

/-- Right-phase entry: `Rmark` on the last cell of the left work block `x`. -/
def Rcfg (a b k m x y : ℕ) : Multi.Cfg 76 2 :=
  lcfg 36 (ones x ++ (zeros m ++ (ones k ++ inp a b))) (0 :: ones y)

/-- One outward/return pass across four separators, appending one destination cell and filling the hole. -/
theorem copy_core (p1 p2 p3 p4 x : ℕ) (L R : List Bit) :
    Goes (cfg 15 (0 :: L) (ones p1 ++ 0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones x ++ 0 :: R))))))
      (cfg 13 (1 :: L) (ones p1 ++ 0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones (x + 1) ++ R)))))) := by
  refine (scanR 15 1 (by row76) p1 _ _).trans machine ?_
  rstep76 17 0
  refine (scanR 17 1 (by row76) p2 _ _).trans machine ?_
  rstep76 19 0
  refine (scanR 19 1 (by row76) p3 _ _).trans machine ?_
  rstep76 21 0
  refine (scanR 21 1 (by row76) p4 _ _).trans machine ?_
  rstep76 23 0
  refine (scanR 23 1 (by row76) x _ _).trans machine ?_
  change Goes (lcfg 23 (0 :: (ones x ++ 0 :: (ones p4 ++ 0 :: (ones p3 ++ 0 :: (ones p2 ++ 0 :: (ones p1 ++ 0 :: L)))))) R) _
  lstep76 16 1
  refine (scanL 16 1 (by row76) x _ _).trans machine ?_
  lstep76 18 0
  refine (scanL 18 1 (by row76) p4 _ _).trans machine ?_
  lstep76 20 0
  refine (scanL 20 1 (by row76) p3 _ _).trans machine ?_
  lstep76 22 0
  refine (scanL 22 1 (by row76) p2 _ _).trans machine ?_
  lstep76 24 0
  refine (scanL 24 1 (by row76) p1 _ _).trans machine ?_
  rstep76 13 1
  simp only [ones_cons]
  done76

/-- An ordinary `Copy` visit on a source cell. -/
theorem copy_visit (p1 p2 p3 p4 x : ℕ) (L R : List Bit) :
    Goes (cfg 13 L (ones (p1 + 1) ++ 0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones x ++ 0 :: R))))))
      (cfg 13 (1 :: L) (ones p1 ++ 0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones (x + 1) ++ R)))))) := by
  change Goes (cfg 13 L (1 :: (ones p1 ++ 0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones x ++ 0 :: R))))))) _
  rstep76 15 0
  exact copy_core p1 p2 p3 p4 x L R

/-- A whole source block, for every length, using one fresh blank per copied cell. -/
theorem copy_block (p1 : ℕ) : ∀ (p2 p3 p4 x : ℕ) (L R : List Bit),
    Goes (cfg 13 L (ones p1 ++ 0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones x ++ (zeros p1 ++ R)))))))
      (cfg 13 (ones p1 ++ L) (0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones (x + p1) ++ R)))))) := by
  induction p1 with
  | zero =>
    intro p2 p3 p4 x L R
    simpa using ReachesM.refl machine (cfg 13 L (0 :: (ones p2 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones x ++ R))))))
  | succ p1 ih =>
    intro p2 p3 p4 x L R
    have h1 := copy_visit p1 p2 p3 p4 x L (zeros p1 ++ R)
    have h2 := ih p2 p3 p4 (x + 1) (1 :: L) R
    have h := h1.trans machine h2
    simp only [ones_cons] at h
    rw [show x + 1 + p1 = x + (p1 + 1) by omega] at h
    simpa only [zeros, List.replicate_succ, List.cons_append] using h

/-- `Copy` on the `a/b` separator: the first `b` cell is erased through `CopyEnd`. -/
theorem copy_b_first (p1 p3 p4 x : ℕ) (L R : List Bit) :
    Goes (cfg 13 L (0 :: (ones (p1 + 1) ++ 0 :: (ones 0 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones x ++ 0 :: R)))))))
      (cfg 13 (1 :: 0 :: L) (ones p1 ++ 0 :: (ones 0 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones (x + 1) ++ R)))))) := by
  rstep76 14 0
  change Goes (cfg 14 (0 :: L) (1 :: (ones p1 ++ 0 :: (ones 0 ++ 0 :: (ones p3 ++ 0 :: (ones p4 ++ 0 :: (ones x ++ 0 :: R))))))) _
  rstep76 15 0
  exact copy_core p1 0 p3 p4 x (0 :: L) R

/-- `Copy` on the `b`/quota separator: the marked quota cell is restored and the head crosses to `Lmark`. -/
theorem copy_end (a : ℕ) (L R : List Bit) :
    Goes (cfg 13 L (0 :: 0 :: (ones 4 ++ 0 :: (ones (a + 1) ++ 0 :: R))))
      (cfg 60 (0 :: (ones (a + 1) ++ 0 :: (ones 5 ++ 0 :: L))) R) := by
  rstep76 14 0
  rstep76 25 1
  refine (scanR 25 1 (by row76) 4 _ _).trans machine ?_
  rstep76 50 0
  change Goes (cfg 50 _ (1 :: (ones a ++ 0 :: R))) _
  rstep76 51 1
  refine (scanR 51 1 (by row76) a _ _).trans machine ?_
  rstep76 60 0
  simp only [ones_cons, Nat.reduceAdd]
  done76

/-- The complete copy from a candidate layout to the first left phase, on a genuinely blank right tail. -/
theorem copy_all (a b : ℕ) :
    Goes (candCfg (a + 1) (b + 1)) (Lcfg (a + 1) (b + 1) 5 1 (a + 1) (b + 1)) := by
  have h1 := copy_block (a + 1) (b + 1) 0 4 0 [] (0 :: 0 :: zeros b)
  have h2 := copy_b_first b 4 (a + 1) 0 (ones (a + 1)) (zeros b)
  have h3 := copy_block b 0 4 (a + 1) 1 (1 :: 0 :: ones (a + 1)) []
  have h4 := copy_end a (ones b ++ 1 :: 0 :: ones (a + 1)) (ones (1 + b))
  simp only [Nat.zero_add, ones, List.replicate_zero, List.nil_append, List.append_nil] at h1 h2 h3 h4
  have h := ((h1.trans machine h2).trans machine h3).trans machine h4
  convert h using 1
  · unfold candCfg
    blank76
  · unfold Lcfg inp
    simp only [ones, zeros, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Nat.add_comm 1 b, ← replicate_cons]

end BBRank.Zaremba76
