import BBRank.Markov65.Macros

/-! The two genuine shared-hit callers, including the one-cell-gap zero caller. All unspecified cells are arbitrary, and no source-mask assumption is used. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

/-- The five actual packed transitions create the temporary A cell and the last-Q hole. -/
theorem zero_prepare (L R : List Bit) :
    Goes (cfg 26 (0 :: 1 :: L) (0 :: R))
      (cfg 59 (1 :: 0 :: 0 :: L) R) := by
  change Goes (lcfg 26 (0 :: 0 :: 1 :: L) R) _
  lstep65 57 1
  lstep65 58 0
  rstep65 19 0
  rstep65 48 0
  rstep65 59 1
  done65

/-- Search crosses an arbitrary zero gap, then the isolated capacity marker. -/
theorem seek_hit (g : ℕ) (L R : List Bit) :
    Goes (cfg 59 L (zeros g ++ 1 :: R)) (cfg 47 (1 :: (zeros g ++ L)) R) := by
  refine (scanR 59 0 (by row65) g L _).trans machine ?_
  rstep65 47 1
  done65

/-- In the Lean partial-transition model, the shared second-hit edge is undefined, not an extra state with a simulated write and move. -/
theorem second_hit_step (L R : List Bit) :
    Multi.step machine (cfg 47 L (1 :: R)) = none := by
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows]

theorem second_hit (L R : List Bit) : HaltsFrom machine (cfg 47 L (1 :: R)) :=
  HaltsFrom.of_step_none machine (second_hit_step L R)

/-- The first hit writes the bit and returns across the marker and arbitrary zero gap to the data discriminator. -/
theorem first_hit_back (g : ℕ) (L R : List Bit) :
    Goes (cfg 47 (1 :: (zeros g ++ 1 :: L)) (0 :: R))
      (lcfg 64 L (1 :: (zeros g ++ 1 :: 1 :: R))) := by
  change Goes (lcfg 47 (0 :: 1 :: (zeros g ++ 1 :: L)) R) _
  lstep65 55 1
  lstep65 60 1
  refine (scanL 60 0 (by row65) g _ _).trans machine ?_
  lstep65 64 1
  done65

/-- Fixed-footprint restoration does not inspect the cell to the right of temporary A. -/
theorem zero_restore (L R : List Bit) :
    Goes (cfg 64 (0 :: L) (0 :: 1 :: R))
      (cfg 6 (1 :: L) (0 :: 0 :: R)) := by
  rstep65 63 0
  change Goes (lcfg 63 (1 :: 0 :: 0 :: L) R) _
  lstep65 3 0
  lstep65 2 0
  rstep65 6 1
  done65

/-- With gap g+1, including g=0, the zero candidate is completely restored and ADVANCE is on the Q/A separator. -/
theorem zero_first_hit (g : ℕ) (L R : List Bit) :
    Goes (cfg 26 (0 :: 1 :: L) (0 :: (zeros g ++ 1 :: 0 :: R)))
      (cfg 6 (1 :: L) (0 :: 0 :: (zeros g ++ 1 :: 1 :: R))) := by
  refine (zero_prepare L _).trans machine ?_
  refine (seek_hit g _ _).trans machine ?_
  refine (first_hit_back g _ _).trans machine ?_
  exact zero_restore L _

theorem zero_second_hit (g : ℕ) (L R : List Bit) :
    HaltsFrom machine (cfg 26 (0 :: 1 :: L) (0 :: (zeros g ++ 1 :: 1 :: R))) := by
  apply HaltsFrom.of_reaches machine (zero_prepare L _)
  apply HaltsFrom.of_reaches machine (seek_hit g _ _)
  exact second_hit _ R

/-- The positive return restores the one Q stride hole. A has length a+2, so the discriminator reads a genuine A one. -/
theorem positive_first_hit (g a p s : ℕ) (L R : List Bit) :
    Goes (cfg 47 (1 :: (zeros g ++ ones (a + 2) ++ 0 :: (ones s ++ 0 :: (ones p ++ 0 :: L)))) (0 :: R))
      (cfg 6 (0 :: L) (ones (p + s + 1) ++ 0 :: (ones (a + 2) ++ zeros g ++ 1 :: 1 :: R))) := by
  have ha : ones (a + 2) = 1 :: 1 :: ones a := by rfl
  rw [ha]
  simp only [List.append_assoc, List.cons_append] at *
  refine (first_hit_back g _ _).trans machine ?_
  lstep65 45 1
  refine (scanL 45 1 (by row65) a _ _).trans machine ?_
  lstep65 42 0
  refine (scanL 42 1 (by row65) s _ _).trans machine ?_
  lstep65 20 1
  refine (scanL 20 1 (by row65) p _ _).trans machine ?_
  rstep65 6 0
  have hj : ones p ++ 1 :: (ones s ++ 0 :: (ones a ++ 1 :: 1 :: (zeros g ++ 1 :: 1 :: R))) =
      ones (p + s + 1) ++ 0 :: 1 :: 1 :: (ones a ++ (zeros g ++ 1 :: 1 :: R)) := by
    simp only [replicate_cons]
    simp only [ones, List.replicate_add, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append, List.append_assoc, replicate_cons]
  simpa only [hj, List.tail_cons] using
    (ReachesM.refl machine (cfg 6 (0 :: L)
      (ones p ++ 1 :: (ones s ++ 0 :: (ones a ++ 1 :: 1 :: (zeros g ++ 1 :: 1 :: R))))))

/-- The caller entering SEEK_HIT after CAP_END has restored the last A cell. -/
theorem positive_second_hit (g : ℕ) (L R : List Bit) :
    HaltsFrom machine (cfg 59 L (zeros g ++ 1 :: 1 :: R)) :=
  HaltsFrom.of_reaches machine (seek_hit g L _) (second_hit _ R)

end BBRank.Markov65
