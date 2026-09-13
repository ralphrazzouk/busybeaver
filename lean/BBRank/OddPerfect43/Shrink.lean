import BBRank.OddPerfect43.Count

/-!
# EXAMINE and SHRINK, with the merged rows checked on their actual input symbols

The SHRINK proof requires at least two cells. This is essential: merged state 30 acts as `SH3` only when the first counter cell is `1`; its `0` branch is `NL1` instead. The invariant below proves that condition, rather than assuming the sampled merge was safe.
-/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

/-- A filled counter of length `d + 2` shrinks to `0 1^d`; the erased last cell is retained as a blank in the right context. -/
theorem shrink_end (d n : ℕ) (L R : List Bit) :
    Goes (lcfg 14 (ones (d + 2) ++ 0 :: (ones n ++ 0 :: L)) (0 :: R))
      (countCfg 0 n 0 d L (0 :: R)) := by
  change Goes (lcfg 14 (1 :: (ones (d + 1) ++ 0 :: (ones n ++ 0 :: L))) (0 :: R)) _
  lstep 13 0
  refine (scanL 13 1 (by row) (d + 1) _ _).trans machine ?_
  rstep 30 0
  change Goes (lcfg 30 (1 :: 0 :: (ones n ++ 0 :: L)) (ones d ++ 0 :: 0 :: R)) _
  lstep 14 0
  lstep 15 0
  refine (scanL 15 1 (by row) n _ _).trans machine ?_
  rstep 1 0
  done_run

/-- EXAMINE of a nonzero pointer skips subtraction, shrinks the modulus, and returns to COUNT. -/
theorem examine_nonzero (p t n : ℕ) (L R : List Bit) :
    Goes (cfg 8 (0 :: (ones n ++ 0 :: L))
        (ones (p + 1) ++ 0 :: (ones t ++ 0 :: R)))
      (countCfg 0 n 0 (p + t) L (0 :: R)) := by
  change Goes (cfg 8 (0 :: (ones n ++ 0 :: L))
    (1 :: (ones p ++ 0 :: (ones t ++ 0 :: R)))) _
  rstep 11 1
  refine (scanR 11 1 (by row) p _ _).trans machine ?_
  rstep 12 1
  refine (scanR 12 1 (by row) t _ _).trans machine ?_
  change Goes (lcfg 12 (0 :: (ones t ++ 1 :: (ones p ++ 1 :: 0 :: (ones n ++ 0 :: L)))) R) _
  lstep 14 0
  have h : ones t ++ 1 :: (ones p ++ 1 :: 0 :: (ones n ++ 0 :: L)) =
      ones (p + t + 2) ++ 0 :: (ones n ++ 0 :: L) := by
    simp only [ones_cons, ← List.append_assoc, ← List.replicate_add]
    congr 2
    omega
  rw [h]
  exact shrink_end (p + t) n L R

/-- EXAMINE of pointer zero and a nontrivial counter enters SUB with the hole at `C[0]`. -/
theorem examine_zero (t : ℕ) (L R : List Bit) :
    Goes (cfg 8 (0 :: L) (0 :: (ones (t + 1) ++ 0 :: R)))
      (lcfg 16 (0 :: L) (0 :: (ones (t + 1) ++ 0 :: R))) := by
  rstep 9 0
  change Goes (lcfg 9 (1 :: 0 :: 0 :: L) (ones t ++ 0 :: R)) _
  lstep 10 1
  lstep 16 0
  done_run

/-- A one-cell counter enters FINAL, not SUB or SHRINK. -/
theorem examine_one (L R : List Bit) :
    Goes (cfg 8 (0 :: L) (0 :: 0 :: R)) (lcfg 24 (0 :: 0 :: L) (0 :: R)) := by
  rstep 9 0
  change Goes (lcfg 9 (0 :: 0 :: 0 :: L) R) _
  lstep 24 0
  done_run

/-- For every nondivisor, one complete test returns to the next smaller modulus without changing the accumulator. -/
theorem count_nondivisor (n t : ℕ) (L R : List Bit) (h : ¬ t + 1 ∣ n) :
    ∃ d, t = d + 1 ∧ Goes (countCfg 0 n 0 t L R) (countCfg 0 n 0 d L (0 :: R)) := by
  obtain ⟨p, u, hlen, hp, hrun⟩ := count_divisibility n t L R
  have hp0 : p ≠ 0 := fun h0 => h (hp.mp h0)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
  refine ⟨p + u, by omega, hrun.trans machine (examine_nonzero p u n L R)⟩

end BBRank.OddPerfect43
