import BBRank.Giuga82.Copy

/-! Scratch cleanup and the nondivisor shrink path, including all relevant overlay symbol preconditions. -/
namespace BBRank.Giuga82
open Turing Multi
open M82 (machine)

/-- Rejected candidate, with only its source left and the head on the blank immediately to its left. -/
def rejectCfg (n : ℕ) : Multi.Cfg 82 2 := cfg 1 [0] (0 :: (ones n ++ [0]))

/-- Clear an arbitrary quotient while retaining an arbitrary ring/right context. -/
theorem clear_quotient (n q : ℕ) (R : List Bit) :
    Goes (lcfg 28 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))) R)
      (cfg 10 [0] (ones (n + 1) ++ 0 :: R)) := by
  lstep82 29 0
  refine (scanL 29 1 (by row82) (n + 1) _ _).trans machine ?_
  lstep82 30 0
  refine (sweepL 30 1 0 (by row82) q _ _).trans machine ?_
  rstep82 31 0
  simp only [zeros_cons]
  change Goes (cfg 31 [0] (zeros (q + 1) ++ (ones (n + 1) ++ 0 :: R))) _
  refine (scanR 31 0 (by row82) (q + 1) _ _).trans machine ?_
  change Goes (lcfg 31 (1 :: (zeros (q + 1) ++ [0])) (ones n ++ 0 :: R)) _
  lstep82 9 1
  rstep82 10 0
  convert ReachesM.refl machine (cfg 10 [0] (ones (n + 1) ++ 0 :: R)) using 1
  blank82

/-- A full ring of at least two cells loses its last cell and gets a fresh first-cell pointer. -/
theorem shrink_full (n q d : ℕ) (R : List Bit) :
    Goes (cfg 26 (ones (d + 2) ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))) (0 :: R))
      (cfg 10 [0] (ones (n + 1) ++ 0 :: 0 :: (ones d ++ 0 :: 0 :: R))) := by
  change Goes (lcfg 26 (0 :: (ones (d + 2) ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))) R) _
  lstep82 68 0
  change Goes (lcfg 68 (1 :: (ones (d + 1) ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))) (0 :: R)) _
  lstep82 27 0
  refine (scanL 27 1 (by row82) (d + 1) _ _).trans machine ?_
  rstep82 66 0
  change Goes (lcfg 66 (1 :: 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))) (ones d ++ 0 :: 0 :: R)) _
  lstep82 28 0
  exact clear_quotient n q _

theorem skip_nondivisor (n q p t : ℕ) (R : List Bit) :
    Goes (cfg 23 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))
      (ones (p + 1) ++ 0 :: (ones t ++ 0 :: R)))
      (cfg 10 [0] (ones (n + 1) ++ 0 :: 0 :: (ones (p + t) ++ 0 :: 0 :: R))) := by
  change Goes (cfg 23 _ (1 :: (ones p ++ 0 :: (ones t ++ 0 :: R)))) _
  rstep82 25 1
  refine (scanR 25 1 (by row82) p _ _).trans machine ?_
  rstep82 26 1
  refine (scanR 26 1 (by row82) t _ _).trans machine ?_
  simp only [ones_cons, ones_append]
  have he : t + 1 + (p + 1) = p + t + 2 := by omega
  rw [he]
  exact shrink_full n q (p + t) R

/-- Rejection fills the internal hole before erasure, and clears either phase-marker value. -/
theorem reject_clear (n q p t : ℕ) (f : Bit) :
    Goes (cfg 74 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))
      (ones p ++ 0 :: (ones t ++ [0, f]))) (rejectCfg (n + 1)) := by
  refine (scanR 74 1 (by row82) p _ _).trans machine ?_
  rstep82 75 1
  refine (scanR 75 1 (by row82) t _ _).trans machine ?_
  rstep82 76 0
  change Goes (lcfg 76 (f :: 0 :: (ones t ++ 1 :: (ones p ++ 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))))) []) _
  refine (goL (q := 76) (q' := 77) (a := f) (w := 0) _ _ (by fin_cases f <;> row82)).trans machine ?_
  lstep82 78 0
  simp only [ones_cons, ones_append]
  refine (sweepL 78 1 0 (by row82) (t + 1 + p) _ _).trans machine ?_
  lstep82 79 0
  refine (scanL 79 1 (by row82) (n + 1) _ _).trans machine ?_
  lstep82 80 0
  refine (sweepL 80 1 0 (by row82) q _ _).trans machine ?_
  rstep82 81 0
  simp only [zeros_cons]
  refine (scanR 81 0 (by row82) (q + 1) _ _).trans machine ?_
  change Goes (lcfg 81 (1 :: (zeros (q + 1) ++ [0]))
    (ones n ++ 0 :: (zeros (t + 1 + p + 1 + 1) ++ []))) _
  lstep82 1 1
  unfold rejectCfg
  change Goes (cfg 1 (zeros q ++ [0]) (0 :: 1 :: (ones n ++ 0 :: (zeros (t + 1 + p + 1 + 1) ++ [])))) _
  convert ReachesM.refl machine (cfg 1 [0] (0 :: (ones (n + 1) ++ [0]))) using 1
  blank82

/-- Every rejection increments by exactly one, including even candidates. -/
theorem reject_next (n : ℕ) : Goes (rejectCfg (n + 1)) (divCfg (n + 2) (n + 2)) := by
  unfold rejectCfg
  change Goes (lcfg 1 [0, 0] (ones (n + 1) ++ [0])) _
  lstep82 2 1
  rstep82 3 0
  exact init_copy (n + 1)

end BBRank.Giuga82
