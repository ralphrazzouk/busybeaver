import BBRank.AlmostPerfect30.Loop

/-! The copy-free reset for an arbitrary capacity `C`, separate from the physical span `M`. Filling stops at the capacity marker, which then moves two cells outward while the span grows by two, so the offset `C - M` is preserved from round to round. The almost-perfect search uses `C = M - 1`; the odd-perfect development is the case `C = M`. -/

namespace BBRank.AlmostPerfect30
open Turing Multi
open M30 (machine)

/-- Clean divisor-one entry with full budget `C` on a physical span `M`. -/
def entryCfg (C M : ℕ) : Multi.Cfg 30 2 :=
  cfg 0 (1 :: 0 :: budget C C) (ones (M - 1) ++ [0])

/-- FILL on the old marker, after all spent budget space has become ones. -/
def filledCfg (C M : ℕ) : Multi.Cfg 30 2 :=
  lcfg 25 [1, 0, 0] (ones (C + 1) ++ 0 :: (ones M ++ [0, 0, 0]))

private theorem marker_reset_aux (C M : ℕ) (L R : List Bit) :
    Goes (lcfg 25 (1 :: 0 :: 0 :: L) (ones (C + 1) ++ 0 :: (ones M ++ 0 :: 0 :: R)))
      (cfg 0 (1 :: 0 :: (ones (C + 2) ++ 0 :: 1 :: L)) (ones (M + 1) ++ R)) := by
  lstep30 2 1
  lstep30 4 1
  rstep30 6 1
  rstep30 27 0
  change Goes (cfg 27 (0 :: 1 :: L) (ones (C + 2) ++ 0 :: (ones M ++ 0 :: 0 :: R))) _
  refine (sweepR 27 1 1 (by row30) (C + 2) _ _).trans machine ?_
  rstep30 14 0
  refine (sweepR 14 1 1 (by row30) M _ _).trans machine ?_
  rstep30 26 1
  change Goes (lcfg 26 (0 :: (ones (M + 1) ++ 0 :: (ones (C + 2) ++ 0 :: 1 :: L))) R) _
  lstep30 28 1
  refine (sweepL 28 1 1 (by row30) (M + 1) _ _).trans machine ?_
  rstep30 26 0
  simp only [ones_cons, List.tail_cons]
  change Goes (cfg 26 (0 :: (ones (C + 2) ++ 0 :: 1 :: L)) (1 :: (ones (M + 1) ++ R))) _
  rstep30 0 1
  done30

/-- The old marker becomes budget; the new marker is two cells further out and the source grows by two cells on the right. -/
theorem marker_reset_run (C M : ℕ) (hM : 1 ≤ M) : Goes (filledCfg C M) (entryCfg (C + 2) (M + 2)) := by
  have h := marker_reset_aux C M [] [0]
  have hs : M + 2 - 1 = M + 1 := by omega
  simpa [filledCfg, entryCfg, budget, hs] using h

private theorem refill_zero_aux (C M : ℕ) :
    Goes (judgeCfg C M 0) (filledCfg C M) := by
  unfold judgeCfg budget
  lstep30 25 1
  refine (sweepL 25 0 1 (by row30) C [1] _).trans machine ?_
  have he : lcfg 25 [1] (ones C ++ 1 :: 0 :: (ones M ++ [0])) = filledCfg C M := by
    unfold filledCfg
    simp only [ones_cons, lcfg_cons]
    blank30
  rw [he]
  done30

private theorem refill_positive_aux (C M s : ℕ) (hB : s + 2 ≤ C) :
    Goes (judgeCfg C M (s + 2)) (filledCfg C M) := by
  unfold judgeCfg budget
  let L := zeros (C - (s + 2)) ++ [1]
  change Goes (lcfg 22 (1 :: 1 :: (ones s ++ 0 :: L)) (0 :: (ones M ++ [0]))) _
  lstep30 23 1
  lstep30 24 1
  refine (sweepL 24 1 1 (by row30) s _ _).trans machine ?_
  lstep30 25 1
  refine (sweepL 25 0 1 (by row30) (C - (s + 2)) [1] _).trans machine ?_
  have he : lcfg 25 [1] (ones (C - (s + 2)) ++ 1 :: (ones s ++ 1 :: 1 :: 0 :: (ones M ++ [0]))) =
      filledCfg C M := by
    simp only [ones_cons, ones_append]
    have hlen : C - (s + 2) + 1 + (s + 2) = C + 1 := by omega
    rw [hlen]
    unfold filledCfg
    simp only [lcfg_cons]
    blank30
  rw [he]
  done30

/-- Every rejecting budget reaches the marker, including a completely empty budget. -/
theorem refill_run (C M B : ℕ) (hB : B ≤ C) (hne : B ≠ 1) :
    Goes (judgeCfg C M B) (filledCfg C M) := by
  rcases B with _ | _ | s
  · exact refill_zero_aux C M
  · exact False.elim (hne rfl)
  · exact refill_positive_aux C M s hB

/-- The full reset from a rejected judgement to the next clean entry, with the capacity offset preserved. -/
theorem final_next (C M B : ℕ) (hM : 1 ≤ M) (hB : B ≤ C) (hne : B ≠ 1) :
    Goes (judgeCfg C M B) (entryCfg (C + 2) (M + 2)) := by
  exact (refill_run C M B hB hne).trans machine (marker_reset_run C M hM)

/-- The marker is separated from a one-cell budget by a nonempty zero gap. FINAL preserves that one before inspecting its blank left neighbour. -/
theorem final_one (C M : ℕ) :
    Goes (judgeCfg C M 1) (lcfg 23 (0 :: (zeros (C - 1) ++ [1])) (1 :: 0 :: (ones M ++ [0]))) ∧
      Multi.step machine (lcfg 23 (0 :: (zeros (C - 1) ++ [1])) (1 :: 0 :: (ones M ++ [0]))) = none := by
  constructor
  · exact goL _ _ (by row30)
  · simp [Multi.step, lcfg, machine_rows, rows]

end BBRank.AlmostPerfect30
