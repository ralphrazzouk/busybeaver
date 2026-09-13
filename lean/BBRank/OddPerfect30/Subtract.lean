import BBRank.OddPerfect30.Macros

/-!
# Saturated subtraction on the actual 30-state table

`SL` handles the deleted `SC`'s job. In the empty case, the proof explicitly follows `SL/0` and the reassigned `ERASE/0` to `CR`; no merge-correctness or unreachable-branch premise is used. Erased budget cells remain visible in the arbitrary left context.
-/

namespace BBRank.OddPerfect30
open Turing Multi
open M30 (machine)

def subCfg (p s : ℕ) (L R : List Bit) : Multi.Cfg 30 2 :=
  lcfg 15 (ones p ++ 0 :: (ones s ++ 0 :: L)) R

theorem sub_positive (p s : ℕ) (L R : List Bit) :
    Goes (subCfg (p + 1) (s + 1) L R) (subCfg p s (0 :: L) (1 :: R)) := by
  unfold subCfg
  change Goes (lcfg 15 (1 :: (ones p ++ 0 :: (ones (s + 1) ++ 0 :: L))) R) _
  lstep30 16 0
  refine (scanL 16 1 (by row30) p _ _).trans machine ?_
  lstep30 17 0
  refine (scanL 17 1 (by row30) (s + 1) _ _).trans machine ?_
  rstep30 18 0
  change Goes (cfg 18 (0 :: L) (1 :: (ones s ++ 0 :: (ones p ++ 0 :: R)))) _
  rstep30 19 0
  refine (scanR 19 1 (by row30) s _ _).trans machine ?_
  rstep30 20 0
  refine (scanR 20 1 (by row30) p _ _).trans machine ?_
  change Goes (lcfg 20 (0 :: (ones p ++ 0 :: (ones s ++ 0 :: 0 :: L))) R) _
  lstep30 15 1
  done30

/-- Empty-budget subtraction turns right at the first blank; it does not scan toward any external capacity marker. -/
theorem sub_zero (p : ℕ) (L R : List Bit) :
    Goes (subCfg (p + 1) 0 L R) (subCfg p 0 L (1 :: R)) := by
  unfold subCfg
  change Goes (lcfg 15 (1 :: (ones p ++ 0 :: 0 :: L)) R) _
  lstep30 16 0
  refine (scanL 16 1 (by row30) p _ _).trans machine ?_
  lstep30 17 0
  rstep30 18 0
  rstep30 20 0
  refine (scanR 20 1 (by row30) p _ _).trans machine ?_
  change Goes (lcfg 20 (0 :: (ones p ++ 0 :: 0 :: L)) R) _
  lstep30 15 1
  done30

/-- An arbitrary prefix is restored and subtracted from the budget, saturating at zero. -/
theorem sub_sweep (p : ℕ) : ∀ s (L R : List Bit),
    Goes (subCfg p s L R)
      (cfg 14 (0 :: (ones (s - p) ++ 0 :: (zeros (min s p) ++ L))) (ones p ++ R)) := by
  induction p with
  | zero =>
    intro s L R
    rstep30 14 0
    simpa using ReachesM.refl machine (cfg 14 (0 :: (ones s ++ 0 :: L)) R)
  | succ p ih =>
    intro s L R
    cases s with
    | zero =>
      have h := (sub_zero p L R).trans machine (ih 0 L (1 :: R))
      simpa only [Nat.zero_sub, Nat.zero_min, List.replicate_zero, List.nil_append, ones_cons] using h
    | succ s =>
      have h := (sub_positive p s L R).trans machine (ih s (0 :: L) (1 :: R))
      simpa [Nat.succ_eq_add_one, Nat.succ_min_succ, List.replicate_succ, replicate_cons] using h

/-- Restore the split and take NEWMARK/1 on a known source one, advancing the divisor by two. -/
theorem sub_run (d r s : ℕ) (L R : List Bit) :
    Goes (subCfg d s L (0 :: (ones (r + 1) ++ 0 :: R)))
      (cfg 0 (ones (d + 2) ++ 0 :: (ones (s - d) ++ 0 :: (zeros (min s d) ++ L)))
        (ones r ++ 0 :: R)) := by
  refine (sub_sweep d s L _).trans machine ?_
  refine (scanR 14 1 (by row30) d _ _).trans machine ?_
  rstep30 27 1
  change Goes (cfg 27 (ones (d + 1) ++ 0 :: (ones (s - d) ++ 0 :: (zeros (min s d) ++ L)))
    (1 :: (ones r ++ 0 :: R))) _
  rstep30 0 1
  done30

end BBRank.OddPerfect30
