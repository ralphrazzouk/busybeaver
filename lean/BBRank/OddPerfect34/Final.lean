import BBRank.OddPerfect34.Loop
import BBRank.OddPerfect34.Copy

/-! FINAL, clearing, and the complete n-to-n+2 reset on the actual shared branches. -/

namespace BBRank.OddPerfect34
open Turing Multi
open M34 (machine)

theorem clear_run (s : ℕ) (L R : List Bit) :
    Goes (lcfg 26 (ones s ++ 0 :: L) R) (cfg 27 (0 :: L) (zeros s ++ R)) := by
  induction s generalizing R with
  | zero => rstep34 27 0; done34
  | succ s ih =>
    change Goes (lcfg 26 (1 :: (ones s ++ 0 :: L)) R) _
    lstep34 26 0
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using ih (0 :: R)

/-- FIND enters g2 on zero for reset, not on the one required by a divisor phase. -/
theorem restart (n : ℕ) :
    Goes (cfg 27 [0] (0 :: (ones (n + 1) ++ [0]))) (phaseCfg 0 n (n + 3)) := by
  rstep34 27 0
  change Goes (lcfg 27 [1, 0, 0] (ones n ++ [0])) _
  lstep34 2 1
  exact reset n

theorem final_empty (n : ℕ) : Goes (finalCfg (n + 1) 0) (phaseCfg 0 n (n + 3)) := by
  unfold finalCfg
  rstep34 27 0
  exact restart n

theorem final_large (s n : ℕ) : Goes (finalCfg (n + 1) (s + 2)) (phaseCfg 0 n (n + 3)) := by
  unfold finalCfg
  change Goes (lcfg 24 (1 :: 1 :: (ones s ++ [0])) (0 :: (ones (n + 1) ++ [0]))) _
  lstep34 25 0
  lstep34 26 0
  refine (clear_run s [] _).trans machine ?_
  have he : zeros s ++ 0 :: 0 :: 0 :: (ones (n + 1) ++ [0]) =
      zeros (s + 2) ++ 0 :: (ones (n + 1) ++ [0]) := by
    simp only [List.replicate_succ, List.cons_append, replicate_cons]
  rw [he]
  refine (scanR 27 0 (by row34) (s + 2) _ _).trans machine ?_
  have h := restart n
  convert h using 1
  blank34

/-- Both rejection cases perform the whole reset, not merely the intermediate g2/0 visit. -/
theorem final_next (n s : ℕ) (hs : s ≠ 1) :
    Goes (finalCfg (n + 1) s) (phaseCfg 0 n (n + 3)) := by
  rcases s with _ | _ | s
  · exact final_empty n
  · exact False.elim (hs rfl)
  · exact final_large s n

/-- Residual one reaches the sole actual undefined transition, ONE/0. -/
theorem final_one (n : ℕ) :
    Goes (finalCfg n 1) (lcfg 25 [0] (0 :: 0 :: (ones n ++ [0]))) ∧
      Multi.step machine (lcfg 25 [0] (0 :: 0 :: (ones n ++ [0]))) = none := by
  constructor
  · exact goL _ _ (by row34)
  · simp [Multi.step, lcfg, machine_rows, rows]

end BBRank.OddPerfect34
