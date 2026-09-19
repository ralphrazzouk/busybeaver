import BBRank.Giuga83.Copy

/-! Scratch cleanup and the nondivisor shrink path, including all relevant overlay symbol preconditions. -/
namespace BBRank.Giuga83
open Turing Multi
open M83 (machine)

/-- Rejected candidate, with only its source left and the head on the blank immediately to its left. -/
def rejectCfg (n : ℕ) : Multi.Cfg 83 2 := cfg 1 [0] (0 :: (ones n ++ [0]))

/-- Clear an arbitrary quotient while retaining an arbitrary ring/right context. -/
theorem clear_quotient (n q : ℕ) (R : List Bit) :
    Goes (lcfg 28 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))) R)
      (cfg 10 [0] (ones (n + 1) ++ 0 :: R)) := by
  lstep83 29 0
  refine (scanL 29 1 (by row83) (n + 1) _ _).trans machine ?_
  lstep83 30 0
  refine (sweepL 30 1 0 (by row83) q _ _).trans machine ?_
  rstep83 31 0
  simp only [zeros_cons]
  change Goes (cfg 31 [0] (zeros (q + 1) ++ (ones (n + 1) ++ 0 :: R))) _
  refine (scanR 31 0 (by row83) (q + 1) _ _).trans machine ?_
  change Goes (lcfg 31 (1 :: (zeros (q + 1) ++ [0])) (ones n ++ 0 :: R)) _
  lstep83 9 1
  rstep83 10 0
  convert ReachesM.refl machine (cfg 10 [0] (ones (n + 1) ++ 0 :: R)) using 1
  blank83

/-- A full ring of at least two cells loses its last cell and gets a fresh first-cell pointer. -/
theorem shrink_full (n q d : ℕ) (R : List Bit) :
    Goes (cfg 26 (ones (d + 2) ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))) (0 :: R))
      (cfg 10 [0] (ones (n + 1) ++ 0 :: 0 :: (ones d ++ 0 :: 0 :: R))) := by
  change Goes (lcfg 26 (0 :: (ones (d + 2) ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))) R) _
  lstep83 69 0
  change Goes (lcfg 69 (1 :: (ones (d + 1) ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))) (0 :: R)) _
  lstep83 27 0
  refine (scanL 27 1 (by row83) (d + 1) _ _).trans machine ?_
  rstep83 67 0
  change Goes (lcfg 67 (1 :: 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))) (ones d ++ 0 :: 0 :: R)) _
  lstep83 28 0
  exact clear_quotient n q _

theorem skip_nondivisor (n q p t : ℕ) (R : List Bit) :
    Goes (cfg 23 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))
      (ones (p + 1) ++ 0 :: (ones t ++ 0 :: R)))
      (cfg 10 [0] (ones (n + 1) ++ 0 :: 0 :: (ones (p + t) ++ 0 :: 0 :: R))) := by
  change Goes (cfg 23 _ (1 :: (ones p ++ 0 :: (ones t ++ 0 :: R)))) _
  rstep83 25 1
  refine (scanR 25 1 (by row83) p _ _).trans machine ?_
  rstep83 26 1
  refine (scanR 26 1 (by row83) t _ _).trans machine ?_
  simp only [ones_cons, ones_append]
  have he : t + 1 + (p + 1) = p + t + 2 := by omega
  rw [he]
  exact shrink_full n q (p + t) R

/-- Rejection fills the internal hole before erasure, and clears either phase-marker value. -/
theorem reject_clear (n q p t : ℕ) (f : Bit) :
    Goes (cfg 75 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))
      (ones p ++ 0 :: (ones t ++ [0, f]))) (rejectCfg (n + 1)) := by
  refine (scanR 75 1 (by row83) p _ _).trans machine ?_
  rstep83 76 1
  refine (scanR 76 1 (by row83) t _ _).trans machine ?_
  rstep83 77 0
  change Goes (lcfg 77 (f :: 0 :: (ones t ++ 1 :: (ones p ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))))) []) _
  refine (goL (q := 77) (q' := 78) (a := f) (w := 0) _ _ (by fin_cases f <;> row83)).trans machine ?_
  lstep83 79 0
  simp only [ones_cons, ones_append]
  refine (sweepL 79 1 0 (by row83) (t + 1 + p) _ _).trans machine ?_
  lstep83 80 0
  refine (scanL 80 1 (by row83) (n + 1) _ _).trans machine ?_
  lstep83 81 0
  refine (sweepL 81 1 0 (by row83) q _ _).trans machine ?_
  rstep83 82 0
  simp only [zeros_cons]
  refine (scanR 82 0 (by row83) (q + 1) _ _).trans machine ?_
  change Goes (lcfg 82 (1 :: (zeros (q + 1) ++ [0]))
    (ones n ++ 0 :: (zeros (t + 1 + p + 1 + 1) ++ []))) _
  lstep83 1 1
  unfold rejectCfg
  change Goes (cfg 1 (zeros q ++ [0]) (0 :: 1 :: (ones n ++ 0 :: (zeros (t + 1 + p + 1 + 1) ++ [])))) _
  convert ReachesM.refl machine (cfg 1 [0] (0 :: (ones (n + 1) ++ [0]))) using 1
  blank83

/-- Every rejection increments by exactly one, including even candidates. -/
theorem reject_next (n : ℕ) : Goes (rejectCfg (n + 1)) (divCfg (n + 2) (n + 2)) := by
  unfold rejectCfg
  change Goes (lcfg 1 [0, 0] (ones (n + 1) ++ [0])) _
  lstep83 2 1
  rstep83 3 0
  exact init_copy (n + 1)

end BBRank.Giuga83
