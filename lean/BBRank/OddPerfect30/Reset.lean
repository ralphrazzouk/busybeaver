import BBRank.OddPerfect30.Loop
import BBRank.OddPerfect30.Timed

/-! The copy-free reset, with exact symbolic runtime. Filling stops at the capacity marker; marker installation and NEWMARK's zero/one routing are proved on explicit tape shapes. -/

namespace BBRank.OddPerfect30
open Turing Multi
open M30 (machine)

/-- Clean divisor-one entry on a full-capacity physical span. -/
def entryCfg (M : ℕ) : Multi.Cfg 30 2 :=
  cfg 0 (1 :: 0 :: budget M M) (ones (M - 1) ++ [0])

/-- FILL on the old marker, after all spent budget space has become ones. -/
def filledCfg (M : ℕ) : Multi.Cfg 30 2 :=
  lcfg 25 [1, 0, 0] (ones (M + 1) ++ 0 :: (ones M ++ [0, 0, 0]))

private theorem marker_reset_aux (M : ℕ) (L R : List Bit) :
    ∃ t, Runs t (lcfg 25 (1 :: 0 :: 0 :: L) (ones (M + 1) ++ 0 :: (ones M ++ 0 :: 0 :: R)))
      (cfg 0 (1 :: 0 :: (ones (M + 2) ++ 0 :: 1 :: L)) (ones (M + 1) ++ R)) ∧ t = 3 * M + 12 := by
  refine ⟨2 + (M + 1) + 1 + 1 + M + 1 + (M + 2) + 1 + 1 + 1 + 1, ?run, by omega⟩
  case run =>
    ltime30 26 1
    ltime30 4 1
    rtime30 6 1
    rtime30 28 0
    change Runs _ (cfg 28 (0 :: 1 :: L) (ones (M + 2) ++ 0 :: (ones M ++ 0 :: 0 :: R))) _
    refine (sweepR_time 28 1 1 (by row30) (M + 2) _ _).trans ?_
    rtime30 14 0
    refine (sweepR_time 14 1 1 (by row30) M _ _).trans ?_
    rtime30 27 1
    change Runs _ (lcfg 27 (0 :: (ones (M + 1) ++ 0 :: (ones (M + 2) ++ 0 :: 1 :: L))) R) _
    ltime30 29 1
    refine (sweepL_time 29 1 1 (by row30) (M + 1) _ _).trans ?_
    rtime30 26 0
    simp only [ones_cons, List.tail_cons]
    change Runs _ (cfg 26 (0 :: (ones (M + 2) ++ 0 :: 1 :: L)) (1 :: (ones (M + 1) ++ R))) _
    rtime30 0 1
    exact Runs.refl _

/-- The old marker becomes budget; the new marker is two cells left and the source grows by two cells on the right. -/
theorem marker_reset_run (M : ℕ) : Runs (3 * M + 12) (filledCfg M) (entryCfg (M + 2)) := by
  obtain ⟨t, h, ht⟩ := marker_reset_aux M [] [0]
  rw [ht] at h
  simpa [filledCfg, entryCfg, budget] using h

private theorem refill_zero_aux (M : ℕ) :
    ∃ t, Runs t (finalCfg M 0) (filledCfg M) ∧ t = M + 1 := by
  refine ⟨0 + M + 1, ?run, by omega⟩
  case run =>
    unfold finalCfg judgeCfg budget
    ltime30 25 1
    refine (sweepL_time 25 0 1 (by row30) M [1] _).trans ?_
    have he : lcfg 25 [1] (ones M ++ 1 :: 0 :: (ones M ++ [0])) = filledCfg M := by
      unfold filledCfg
      simp only [ones_cons, lcfg_cons]
      blank30
    rw [he]
    exact Runs.refl _

private theorem refill_positive_aux (M s : ℕ) (hB : s + 2 ≤ M) :
    ∃ t, Runs t (finalCfg M (s + 2)) (filledCfg M) ∧ t = M + 1 := by
  refine ⟨0 + (M - (s + 2)) + 1 + s + 1 + 1, ?run, by omega⟩
  case run =>
    unfold finalCfg judgeCfg budget
    let L := zeros (M - (s + 2)) ++ [1]
    change Runs _ (lcfg 22 (1 :: 1 :: (ones s ++ 0 :: L)) (0 :: (ones M ++ [0]))) _
    ltime30 23 1
    ltime30 24 1
    refine (sweepL_time 24 1 1 (by row30) s _ _).trans ?_
    ltime30 25 1
    refine (sweepL_time 25 0 1 (by row30) (M - (s + 2)) [1] _).trans ?_
    have he : lcfg 25 [1] (ones (M - (s + 2)) ++ 1 :: (ones s ++ 1 :: 1 :: 0 :: (ones M ++ [0]))) =
        filledCfg M := by
      simp only [ones_cons, ones_append]
      have hlen : M - (s + 2) + 1 + (s + 2) = M + 1 := by omega
      rw [hlen]
      unfold filledCfg
      simp only [lcfg_cons]
      blank30
    rw [he]
    exact Runs.refl _

/-- Every rejecting budget reaches the marker in exactly M+1 steps, including completely empty budgets. -/
theorem refill_run (M B : ℕ) (hB : B ≤ M) (hne : B ≠ 1) :
    Runs (M + 1) (finalCfg M B) (filledCfg M) := by
  rcases B with _ | _ | s
  · obtain ⟨t, h, ht⟩ := refill_zero_aux M
    simpa only [ht] using h
  · exact False.elim (hne rfl)
  · obtain ⟨t, h, ht⟩ := refill_positive_aux M s hB
    simpa only [ht] using h

/-- Exact full reset contract; it is valid in particular for the even capacity-two boot and every proper even capacity. -/
theorem reset_run (M B : ℕ) (hB : B ≤ M) (hne : B ≠ 1) :
    Runs (4 * M + 13) (finalCfg M B) (entryCfg (M + 2)) := by
  have h := (refill_run M B hB hne).trans (marker_reset_run M)
  have he : (3 * M + 12) + (M + 1) = 4 * M + 13 := by omega
  simpa only [he] using h

theorem final_next (M B : ℕ) (hB : B ≤ M) (hne : B ≠ 1) :
    Goes (finalCfg M B) (entryCfg (M + 2)) := (reset_run M B hB hne).goes

/-- The marker is separated from a one-cell budget by a nonempty zero gap. FINAL preserves that one before inspecting its blank left neighbour. -/
theorem final_one (M : ℕ) :
    Goes (finalCfg M 1) (lcfg 23 (0 :: (zeros (M - 1) ++ [1])) (1 :: 0 :: (ones M ++ [0]))) ∧
      Multi.step machine (lcfg 23 (0 :: (zeros (M - 1) ++ [1])) (1 :: 0 :: (ones M ++ [0]))) = none := by
  constructor
  · exact goL _ _ (by row30)
  · simp [Multi.step, lcfg, machine_rows, rows]

end BBRank.OddPerfect30
