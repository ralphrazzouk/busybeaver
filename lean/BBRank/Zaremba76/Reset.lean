import BBRank.Zaremba76.Kernel

/-! The shared quota reset after a nonterminal split. The whole quota is erased, the input/quota separator is temporarily filled, the zero-only allocation chain rewrites `1^5` with its first cell marked, and the filled separator routes `InitBackMarked` through `CopyEnd`/`CopyDoneQ` back to the work. A left split erases the first right-block cell so that `Lmark` reads 0 and enters the right kernel; a right split leaves the work intact and `Lmark` starts an ordinary left phase. All block lengths, the gap, and both contexts are symbolic. -/
namespace BBRank.Zaremba76
open Turing Multi
open M76 (machine)

theorem goes_of_eq {c c' : Multi.Cfg 76 2} (h : c = c') : Goes c c' := by
  subst h; exact ReachesM.refl machine c

/-- `ResetWalkX` on the last gap cell: erase the quota `1^(k+1)`, fill the input/quota separator, and turn into `InitQ0` on the (erased) first quota cell. -/
theorem reset_walk (a b k G : ℕ) (R : List Bit) :
    Goes (lcfg 56 (zeros (G + 1) ++ (ones (k + 1) ++ inp a b)) R)
      (cfg 44 (1 :: (ones b ++ 0 :: ones a)) (zeros (k + G + 2) ++ R)) := by
  unfold inp
  change Goes (lcfg 56 (0 :: (zeros G ++ (ones (k + 1) ++ (0 :: (ones b ++ 0 :: ones a))))) R) _
  lstep76 57 0
  refine (scanL 57 0 (by row76) G _ _).trans machine ?_
  change Goes (lcfg 57 (1 :: (ones k ++ (0 :: (ones b ++ 0 :: ones a)))) (zeros G ++ 0 :: R)) _
  lstep76 58 0
  refine (sweepL 58 1 0 (by row76) k _ _).trans machine ?_
  change Goes (lcfg 58 (0 :: (ones b ++ 0 :: ones a)) (zeros k ++ 0 :: (zeros G ++ 0 :: R))) _
  rstep76 44 1
  simp only [zeros_cons, zeros_append]
  exact goes_of_eq (congrArg (fun n => cfg 44 (1 :: (ones b ++ 0 :: ones a)) (zeros n ++ R)) (by omega))

/-- The zero-only allocation chain: `InitQ0` leaves the first quota cell blank, `InitQ1`–`InitQ4` write `1^4`, `InitTurn` turns on the following blank, and `InitBackQ` returns to `InitBackMarked` on the cell left of the quota. Needs six blanks. -/
theorem alloc_chain (L R : List Bit) :
    Goes (cfg 44 L (zeros 6 ++ R)) (lcfg 10 L (0 :: (ones 4 ++ 0 :: R))) := by
  change Goes (cfg 44 L (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: R)) _
  rstep76 4 0
  rstep76 5 1
  rstep76 6 1
  rstep76 7 1
  rstep76 8 1
  change Goes (lcfg 8 (0 :: 1 :: 1 :: 1 :: 1 :: 0 :: L) R) _
  lstep76 9 0
  lstep76 9 1
  lstep76 9 1
  lstep76 9 1
  lstep76 9 1
  lstep76 10 0
  done76

/-- Reset return: `InitBackMarked` reads the filled separator, restores it, `CopyEnd` restores the marked first quota cell, and `CopyDoneQ` crosses the quota into `ReturnL`, which crosses the remaining gap. The quota is `1^5` again with the original left boundary. -/
theorem reset_return (a b e : ℕ) (R : List Bit) :
    Goes (cfg 44 (1 :: (ones b ++ 0 :: ones a)) (zeros (e + 6) ++ R))
      (cfg 50 (zeros (e + 1) ++ (ones 5 ++ inp a b)) R) := by
  rw [show e + 6 = 6 + e by omega, ← zeros_append]
  refine (alloc_chain _ _).trans machine ?_
  rstep76 14 0
  rstep76 25 1
  refine (scanR 25 1 (by row76) 4 _ _).trans machine ?_
  rstep76 50 0
  refine (scanR 50 0 (by row76) e _ _).trans machine ?_
  unfold inp
  simp only [ones_cons, zeros_cons, Nat.reduceAdd]
  done76

/-- The full reset from `ResetWalkX` on the last gap cell: quota `1^(k+1)`, gap `G+1`, both restored to quota `1^5` and gap `e+1` where `k + G = e + 4`; `ReturnL` is on the first cell right of the gap. -/
theorem reset_core (a b k G e : ℕ) (R : List Bit) (h : k + G = e + 4) :
    Goes (lcfg 56 (zeros (G + 1) ++ (ones (k + 1) ++ inp a b)) R)
      (cfg 50 (zeros (e + 1) ++ (ones 5 ++ inp a b)) R) := by
  refine (reset_walk a b k G R).trans machine ?_
  rw [show k + G + 2 = e + 6 by omega]
  exact reset_return a b e R

/-- Nonterminal left split `1^(r+1) 0 1^(s+1)`: `Lsplit` erases the first right cell, the reset runs, `EnterL` crosses the left block, `Lmark` reads the erased cell, restores it, and `EnterR` turns into `Rmark` on the last left cell. Quota `k+1 ≥ 1` and gap `G+1 ≥ 1` with `k + G = e + 4` give the new gap `e + 1`. -/
theorem reset_left (a b k G e r s : ℕ) (R : List Bit) (h : k + G = e + 4) :
    Goes (LsplitCfg (ones (k + 1) ++ inp a b) (G + 1) (r + 1) (s + 1) R)
      (RcfgR a b 5 (e + 1) (r + 1) (s + 1) R) := by
  unfold LsplitCfg RcfgR
  change Goes (lcfg 33 (1 :: 0 :: (ones (r + 1) ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp a b)))) (ones s ++ 0 :: R)) _
  lstep76 59 0
  lstep76 56 0
  refine (scanL 56 1 (by row76) (r + 1) _ _).trans machine ?_
  refine (reset_core a b k G e _ h).trans machine ?_
  change Goes (cfg 50 _ (1 :: (ones r ++ 0 :: 0 :: (ones s ++ 0 :: R)))) _
  rstep76 51 1
  refine (scanR 51 1 (by row76) r _ _).trans machine ?_
  rstep76 60 0
  change Goes (lcfg 60 (0 :: 0 :: (ones r ++ 1 :: (zeros (e + 1) ++ (ones 5 ++ inp a b)))) (ones s ++ 0 :: R)) _
  lstep76 55 1
  lstep76 36 0
  simp only [ones_cons]
  done76

/-- Nonterminal right split `1^(j+1) 0 1^r`: the work is intact, the reset runs, `EnterL` crosses the left block, and `Lmark` reads the first right cell for an ordinary left phase. -/
theorem reset_right (a b k G e j r : ℕ) (R : List Bit) (h : k + G = e + 4) :
    Goes (RsplitCfg (ones (k + 1) ++ inp a b) (G + 1) (j + 1) r R)
      (LcfgR a b 5 (e + 1) (j + 1) r R) := by
  unfold RsplitCfg LcfgR
  change Goes (lcfg 43 (1 :: (ones j ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp a b)))) (0 :: (ones r ++ 0 :: R))) _
  lstep76 56 1
  refine (scanL 56 1 (by row76) j _ _).trans machine ?_
  refine (reset_core a b k G e _ h).trans machine ?_
  simp only [ones_cons]
  change Goes (cfg 50 _ (1 :: (ones j ++ 0 :: (ones r ++ 0 :: R)))) _
  rstep76 51 1
  refine (scanR 51 1 (by row76) j _ _).trans machine ?_
  rstep76 60 0
  simp only [ones_cons]
  done76

end BBRank.Zaremba76
