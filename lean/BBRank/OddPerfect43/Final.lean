import BBRank.OddPerfect43.Rebuild
import BBRank.OddPerfect43.Tape

/-! FINAL's decision and clearing paths, on arbitrary source and accumulator lengths. -/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

/-- The one-cell counter reaches `CJ`, preserving both number and accumulator. -/
theorem final_entry (n s : ℕ) (L R : List Bit) :
    Goes (cfg 8 (0 :: (ones (n + 1) ++ 0 :: (ones s ++ 0 :: L))) (0 :: 0 :: R))
      (lcfg 26 (ones s ++ 0 :: L) (0 :: (ones (n + 1) ++ 0 :: 0 :: 0 :: R))) := by
  refine (examine_one _ R).trans machine ?_
  lstep 24 0
  lstep 24 0
  change Goes (lcfg 24 (1 :: (ones n ++ 0 :: (ones s ++ 0 :: L))) (0 :: 0 :: 0 :: R)) _
  lstep 25 1
  refine (scanL 25 1 (by row) n _ _).trans machine ?_
  lstep 26 0
  simp only [ones_cons]
  done_run

/-- CLR erases an arbitrary accumulator prefix before returning right. -/
theorem clear_run (s : ℕ) (L R : List Bit) :
    Goes (lcfg 28 (ones s ++ 0 :: L) R) (cfg 29 (0 :: L) (List.replicate s 0 ++ R)) := by
  induction s generalizing R with
  | zero =>
    rstep 29 0
    done_run
  | succ s ih =>
    change Goes (lcfg 28 (1 :: (ones s ++ 0 :: L)) R) _
    lstep 28 0
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using ih (0 :: R)

/-- The two blanks immediately before `n` become the new source hole and the other new source cell. -/
theorem restart (n : ℕ) (L R : List Bit) :
    Goes (cfg 29 (0 :: L) (0 :: (ones (n + 1) ++ R)))
      (cfg 32 (0 :: L) (ones (n + 2) ++ R)) := by
  rstep 29 0
  change Goes (lcfg 29 (1 :: 0 :: 0 :: L) (ones n ++ R)) _
  lstep 30 1
  lstep 0 1
  rstep 32 0
  done_run

/-- Empty accumulator: FINAL does not halt, and begins rebuilding at `n + 2`. -/
theorem final_empty (n : ℕ) (L R : List Bit) :
    Goes (lcfg 26 (0 :: 0 :: L) (0 :: (ones (n + 1) ++ R)))
      (cfg 32 (0 :: 0 :: L) (ones (n + 2) ++ R)) := by
  rstep 29 0
  exact restart n (0 :: L) R

/-- Accumulator at least two: erase it and begin rebuilding at `n + 2`. -/
theorem final_large (s n : ℕ) (L R : List Bit) :
    Goes (lcfg 26 (ones (s + 2) ++ 0 :: L) (0 :: (ones (n + 1) ++ R)))
      (cfg 32 (0 :: (List.replicate (s + 1) 0 ++ 0 :: L)) (ones (n + 2) ++ R)) := by
  change Goes (lcfg 26 (1 :: 1 :: (ones s ++ 0 :: L)) (0 :: (ones (n + 1) ++ R))) _
  lstep 27 0
  lstep 28 0
  refine (clear_run s L _).trans machine ?_
  have h : List.replicate s (0 : Bit) ++ 0 :: 0 :: 0 :: (ones (n + 1) ++ R) =
      List.replicate (s + 2) 0 ++ 0 :: (ones (n + 1) ++ R) := by
    simp only [List.replicate_succ, List.cons_append, replicate_cons]
  rw [h]
  refine (scanR 29 0 (by row) (s + 2) _ _).trans machine ?_
  exact restart n _ R

/-- Accumulator exactly one: the next state is the actual undefined table row. -/
theorem final_one (L R : List Bit) :
    Goes (lcfg 26 (1 :: 0 :: L) R) (lcfg 27 (0 :: L) (0 :: R)) ∧
      Multi.step machine (lcfg 27 (0 :: L) (0 :: R)) = none := by
  constructor
  · exact goL _ _ (by row)
  · simp [Multi.step, lcfg, machine_rows, rows]

end BBRank.OddPerfect43
