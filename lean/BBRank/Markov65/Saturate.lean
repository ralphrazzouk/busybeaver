import BBRank.Markov65.Macros

/-! Saturating A -= 2Q on the literal table, with restoration of every travelling Q hole. The gap starts with a zero; its remainder and both outer contexts are unrestricted. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

def advanceCfg (q a : ℕ) (L R : List Bit) : Multi.Cfg 65 2 :=
  cfg 6 L (ones q ++ 0 :: (ones a ++ 0 :: R))

theorem saturate_hole_zero (s : ℕ) (L R : List Bit) :
    Goes (cfg 5 (0 :: L) (ones s ++ 0 :: 0 :: R))
      (advanceCfg s 0 (1 :: L) R) := by
  refine (scanR 5 1 (by row65) s _ _).trans machine ?_
  rstep65 61 0
  change Goes (lcfg 61 (0 :: 0 :: (ones s ++ 0 :: L)) R) _
  lstep65 62 0
  lstep65 2 0
  refine (scanL 2 1 (by row65) s _ _).trans machine ?_
  rstep65 6 1
  done65

theorem saturate_hole_one (s : ℕ) (L R : List Bit) :
    Goes (cfg 5 (0 :: L) (ones s ++ 0 :: 1 :: 0 :: R))
      (advanceCfg s 0 (1 :: L) (0 :: R)) := by
  refine (scanR 5 1 (by row65) s _ _).trans machine ?_
  rstep65 61 0
  rstep65 61 1
  change Goes (lcfg 61 (0 :: 1 :: 0 :: (ones s ++ 0 :: L)) R) _
  lstep65 62 0
  lstep65 63 0
  lstep65 2 0
  refine (scanL 2 1 (by row65) s _ _).trans machine ?_
  rstep65 6 1
  done65

theorem saturate_hole_two (s a : ℕ) (L R : List Bit) :
    Goes (cfg 5 (0 :: L) (ones s ++ 0 :: (ones (a + 2) ++ 0 :: R)))
      (advanceCfg s a (1 :: L) (0 :: 0 :: R)) := by
  refine (scanR 5 1 (by row65) s _ _).trans machine ?_
  rstep65 61 0
  refine (scanR 61 1 (by row65) (a + 2) _ _).trans machine ?_
  change Goes (lcfg 61 (0 :: 1 :: 1 :: (ones a ++ 0 :: (ones s ++ 0 :: L))) R) _
  lstep65 62 0
  lstep65 63 0
  lstep65 3 0
  refine (scanL 3 1 (by row65) a _ _).trans machine ?_
  lstep65 2 0
  refine (scanL 2 1 (by row65) s _ _).trans machine ?_
  rstep65 6 1
  simpa only [advanceCfg, zeros_cons] using
    (ReachesM.refl machine (cfg 6 (1 :: L) (ones s ++ 0 :: (ones a ++ 0 :: 0 :: 0 :: R))))

/-- One Q unit always finishes, even after A has become empty. -/
theorem saturate_unit (s a : ℕ) (L R : List Bit) :
    Goes (advanceCfg (s + 1) a L R)
      (advanceCfg s (a - 2) (1 :: L) (zeros (min a 2) ++ R)) := by
  change Goes (cfg 6 L (1 :: (ones s ++ 0 :: (ones a ++ 0 :: R)))) _
  rstep65 5 0
  rcases a with _ | a
  · exact saturate_hole_zero s L R
  rcases a with _ | a
  · exact saturate_hole_one s L R
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, show min (a + 1 + 1) 2 = 2 by omega]
    using saturate_hole_two s a L R

/-- An unbounded pass restores all Q cells and erases exactly min(A,2Q) A cells. Its endpoint is ADVANCE on the Q/A separator, not a new candidate test. -/
theorem saturate_pass (q : ℕ) : ∀ a (L R : List Bit),
    Goes (advanceCfg q a L R)
      (advanceCfg 0 (a - 2 * q) (ones q ++ L) (zeros (min a (2 * q)) ++ R)) := by
  induction q with
  | zero =>
    intro a L R
    simpa [advanceCfg] using ReachesM.refl machine (advanceCfg 0 a L R)
  | succ q ih =>
    intro a L R
    have h := (saturate_unit q a L R).trans machine
      (ih (a - 2) (1 :: L) (zeros (min a 2) ++ R))
    have hsub : a - 2 - 2 * q = a - 2 * (q + 1) := by omega
    have hmin : min (a - 2) (2 * q) + min a 2 = min a (2 * (q + 1)) := by omega
    simpa only [hsub, ones_cons, ← List.append_assoc, ← List.replicate_add, hmin] using h

end BBRank.Markov65
