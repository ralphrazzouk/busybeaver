import BBRank.OddMultiperfect31.Loop

/-! The copy-free reset for an arbitrary capacity `C`, separate from the physical span `M`. Filling stops at the capacity marker, which then moves two cells outward while the span grows by two, so the offset `C - M` is preserved from round to round. The multiperfect search uses `C = M - 1`, the represented odd number itself. The judge halts on an empty budget, and every positive residual is refilled through SEEK. -/

namespace BBRank.OddMultiperfect31
open Turing Multi
open M31 (machine)

/-- Clean divisor-one entry with full budget `C` on a physical span `M`. -/
def entryCfg (C M : ℕ) : Multi.Cfg 31 2 :=
  cfg 0 (1 :: 0 :: budget C C) (ones (M - 1) ++ [0])

/-- FILL on the old marker, after all spent budget space has become ones. -/
def filledCfg (C M : ℕ) : Multi.Cfg 31 2 :=
  lcfg 25 [1, 0, 0] (ones (C + 1) ++ 0 :: (ones M ++ [0, 0, 0]))

private theorem marker_reset_aux (C M : ℕ) (L R : List Bit) :
    Goes (lcfg 25 (1 :: 0 :: 0 :: L) (ones (C + 1) ++ 0 :: (ones M ++ 0 :: 0 :: R)))
      (cfg 0 (1 :: 0 :: (ones (C + 2) ++ 0 :: 1 :: L)) (ones (M + 1) ++ R)) := by
  lstep31 2 1
  lstep31 4 1
  rstep31 6 1
  rstep31 27 0
  change Goes (cfg 27 (0 :: 1 :: L) (ones (C + 2) ++ 0 :: (ones M ++ 0 :: 0 :: R))) _
  refine (sweepR 27 1 1 (by row31) (C + 2) _ _).trans machine ?_
  rstep31 14 0
  refine (sweepR 14 1 1 (by row31) M _ _).trans machine ?_
  rstep31 26 1
  change Goes (lcfg 26 (0 :: (ones (M + 1) ++ 0 :: (ones (C + 2) ++ 0 :: 1 :: L))) R) _
  lstep31 28 1
  refine (sweepL 28 1 1 (by row31) (M + 1) _ _).trans machine ?_
  rstep31 26 0
  simp only [ones_cons, List.tail_cons]
  change Goes (cfg 26 (0 :: (ones (C + 2) ++ 0 :: 1 :: L)) (1 :: (ones (M + 1) ++ R))) _
  rstep31 0 1
  done31

/-- The old marker becomes budget; the new marker is two cells further out and the source grows by two cells on the right. -/
theorem marker_reset_run (C M : ℕ) (hM : 1 ≤ M) : Goes (filledCfg C M) (entryCfg (C + 2) (M + 2)) := by
  have h := marker_reset_aux C M [] [0]
  have hs : M + 2 - 1 = M + 1 := by omega
  simpa [filledCfg, entryCfg, budget, hs] using h

/-- Every positive residual: FINAL steps onto the budget, SEEK crosses it, and FILL fills the gap up to the marker. -/
theorem refill_run (C M s : ℕ) (hB : s + 1 ≤ C) :
    Goes (judgeCfg C M (s + 1)) (filledCfg C M) := by
  unfold judgeCfg budget
  let L := zeros (C - (s + 1)) ++ [1]
  change Goes (lcfg 22 (1 :: (ones s ++ 0 :: L)) (0 :: (ones M ++ [0]))) _
  lstep31 24 1
  refine (sweepL 24 1 1 (by row31) s _ _).trans machine ?_
  lstep31 25 1
  refine (sweepL 25 0 1 (by row31) (C - (s + 1)) [1] _).trans machine ?_
  have he : lcfg 25 [1] (ones (C - (s + 1)) ++ 1 :: (ones s ++ 1 :: 0 :: (ones M ++ [0]))) =
      filledCfg C M := by
    simp only [ones_cons, ones_append]
    rw [show C - (s + 1) + 1 + (s + 1) = C + 1 by omega]
    unfold filledCfg
    simp only [lcfg_cons]
    blank31
  rw [he]
  done31

/-- The full reset from a rejected judgement to the next clean entry, with the capacity offset preserved. -/
theorem final_next (C M B : ℕ) (hM : 1 ≤ M) (hB : B ≤ C) (hpos : 1 ≤ B) :
    Goes (judgeCfg C M B) (entryCfg (C + 2) (M + 2)) := by
  obtain ⟨s, rfl⟩ : ∃ s, B = s + 1 := ⟨B - 1, by omega⟩
  exact (refill_run C M s hB).trans machine (marker_reset_run C M hM)

/-- An empty budget: FINAL reads the blank next to the source and has no transition. -/
theorem final_zero (C M : ℕ) : Multi.step machine (judgeCfg C M 0) = none := by
  unfold judgeCfg budget
  simp [Multi.step, lcfg, machine_rows, rows]

end BBRank.OddMultiperfect31
