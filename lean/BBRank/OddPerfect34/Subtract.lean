import BBRank.OddPerfect34.Macros

/-!
# Saturated subtraction on the actual 34-state table

`SL` handles the deleted `SC`'s job. In the empty case, the proof explicitly follows `SL/0` and the reassigned `ERASE/0` to `CR`; no merge-correctness or unreachable-branch premise is used. Erased budget cells remain visible in the arbitrary left context.
-/

namespace BBRank.OddPerfect34
open Turing Multi
open M34 (machine)

def subCfg (p s : ℕ) (L R : List Bit) : Multi.Cfg 34 2 :=
  lcfg 17 (ones p ++ 0 :: (ones s ++ 0 :: L)) R

theorem sub_positive (p s : ℕ) (L R : List Bit) :
    Goes (subCfg (p + 1) (s + 1) L R) (subCfg p s (0 :: L) (1 :: R)) := by
  unfold subCfg
  change Goes (lcfg 17 (1 :: (ones p ++ 0 :: (ones (s + 1) ++ 0 :: L))) R) _
  lstep34 18 0
  refine (scanL 18 1 (by row34) p _ _).trans machine ?_
  lstep34 19 0
  refine (scanL 19 1 (by row34) (s + 1) _ _).trans machine ?_
  rstep34 20 0
  change Goes (cfg 20 (0 :: L) (1 :: (ones s ++ 0 :: (ones p ++ 0 :: R)))) _
  rstep34 21 0
  refine (scanR 21 1 (by row34) s _ _).trans machine ?_
  rstep34 22 0
  refine (scanR 22 1 (by row34) p _ _).trans machine ?_
  change Goes (lcfg 22 (0 :: (ones p ++ 0 :: (ones s ++ 0 :: 0 :: L))) R) _
  lstep34 17 1
  done34

/-- The two-zero empty-budget route is the coordinated 35-to-34 reduction's critical case. -/
theorem sub_zero (p : ℕ) (L R : List Bit) :
    Goes (subCfg (p + 1) 0 L R) (subCfg p 0 L (1 :: R)) := by
  unfold subCfg
  change Goes (lcfg 17 (1 :: (ones p ++ 0 :: 0 :: L)) R) _
  lstep34 18 0
  refine (scanL 18 1 (by row34) p _ _).trans machine ?_
  lstep34 19 0
  rstep34 20 0
  rstep34 22 0
  refine (scanR 22 1 (by row34) p _ _).trans machine ?_
  change Goes (lcfg 22 (0 :: (ones p ++ 0 :: 0 :: L)) R) _
  lstep34 17 1
  done34

/-- An arbitrary prefix is restored and subtracted from the budget, saturating at zero. -/
theorem sub_sweep (p : ℕ) : ∀ s (L R : List Bit),
    Goes (subCfg p s L R)
      (cfg 16 (0 :: (ones (s - p) ++ 0 :: (zeros (min s p) ++ L))) (ones p ++ R)) := by
  induction p with
  | zero =>
    intro s L R
    rstep34 16 0
    simpa using ReachesM.refl machine (cfg 16 (0 :: (ones s ++ 0 :: L)) R)
  | succ p ih =>
    intro s L R
    cases s with
    | zero =>
      have h := (sub_zero p L R).trans machine (ih 0 L (1 :: R))
      simpa only [Nat.zero_sub, Nat.zero_min, List.replicate_zero, List.nil_append, ones_cons] using h
    | succ s =>
      have h := (sub_positive p s L R).trans machine (ih s (0 :: L) (1 :: R))
      simpa [Nat.succ_eq_add_one, Nat.succ_min_succ, List.replicate_succ, replicate_cons] using h

/-- Restore the split cell and resume g2 one cell farther into the unchanged source span. -/
theorem sub_run (d r s : ℕ) (L R : List Bit) :
    Goes (subCfg d s L (0 :: (ones (r + 1) ++ 0 :: R)))
      (cfg 2 (ones (d + 1) ++ 0 :: (ones (s - d) ++ 0 :: (zeros (min s d) ++ L)))
        (ones (r + 1) ++ 0 :: R)) := by
  refine (sub_sweep d s L _).trans machine ?_
  refine (scanR 16 1 (by row34) d _ _).trans machine ?_
  rstep34 2 1
  done34

end BBRank.OddPerfect34
