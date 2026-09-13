import BBRank.OddPerfect43.Shrink

/-!
# SUB on arbitrary unary accumulators

The positive branch uses the `1` row of merged state 0 (`Y5`), while boot uses its `0` row (`NL2`). The proof exposes the erased leftmost accumulator cell in the left context. The empty branch is saturating: the actual table leaves the accumulator empty, rather than writing the sentinel mentioned in the builder's prose.
-/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

/-- `Y1` immediately left of the current counter hole. -/
def subCfg (p t n s : ℕ) (L R : List Bit) : Multi.Cfg 43 2 :=
  lcfg 16 (ones p ++ 0 :: (ones n ++ 0 :: (ones s ++ 0 :: L)))
    (0 :: (ones t ++ 0 :: R))

/-- `ADV` immediately right of a refilled counter hole. -/
def advCfg (p t n s : ℕ) (L R : List Bit) : Multi.Cfg 43 2 :=
  cfg 23 (ones (p + 1) ++ 0 :: (ones n ++ 0 :: (ones s ++ 0 :: L)))
    (ones t ++ 0 :: R)

/-- One SUB visit decrements a positive accumulator and restores the counter hole. -/
theorem sub_positive (p t n s : ℕ) (L R : List Bit) :
    Goes (subCfg p t n (s + 1) L R) (advCfg p t n s (0 :: L) R) := by
  unfold subCfg advCfg
  refine (scanL 16 1 (by row) p _ _).trans machine ?_
  lstep 17 0
  refine (scanL 17 1 (by row) n _ _).trans machine ?_
  lstep 18 0
  change Goes (lcfg 18 (1 :: (ones s ++ 0 :: L))
    (0 :: (ones n ++ 0 :: (ones p ++ 0 :: (ones t ++ 0 :: R))))) _
  lstep 19 1
  refine (scanL 19 1 (by row) s _ _).trans machine ?_
  rstep 0 0
  simp only [ones_cons]
  change Goes (cfg 0 (0 :: L)
    (1 :: (ones s ++ 0 :: (ones n ++ 0 :: (ones p ++ 0 :: (ones t ++ 0 :: R)))))) _
  rstep 20 0
  refine (scanR 20 1 (by row) s _ _).trans machine ?_
  rstep 21 0
  refine (scanR 21 1 (by row) n _ _).trans machine ?_
  rstep 22 0
  refine (scanR 22 1 (by row) p _ _).trans machine ?_
  rstep 23 1
  done_run

/-- Once empty, SUB stays empty and does not write any overflow sentinel. -/
theorem sub_zero (p t n : ℕ) (L R : List Bit) :
    Goes (subCfg p t n 0 L R) (advCfg p t n 0 L R) := by
  unfold subCfg advCfg
  refine (scanL 16 1 (by row) p _ _).trans machine ?_
  lstep 17 0
  refine (scanL 17 1 (by row) n _ _).trans machine ?_
  lstep 18 0
  rstep 20 0
  rstep 21 0
  refine (scanR 21 1 (by row) n _ _).trans machine ?_
  rstep 22 0
  refine (scanR 22 1 (by row) p _ _).trans machine ?_
  rstep 23 1
  done_run

/-- ADV moves the counter hole one cell right when another cell remains. -/
theorem advance_sub (p t n s : ℕ) (L R : List Bit) :
    Goes (advCfg p (t + 1) n s L R) (subCfg (p + 1) t n s L R) := by
  unfold advCfg subCfg
  change Goes (lcfg 23 (1 :: (ones (p + 1) ++ 0 :: (ones n ++ 0 :: (ones s ++ 0 :: L))))
    (ones t ++ 0 :: R)) _
  lstep 16 0
  done_run

/-- An unbounded SUB sweep subtracts the number of visited cells, saturating at zero; it records exactly how many accumulator cells were erased. -/
theorem sub_sweep (t p n s : ℕ) (L R : List Bit) :
    Goes (subCfg p t n s L R)
      (advCfg (p + t) 0 n (s - (t + 1))
        (List.replicate (min s (t + 1)) 0 ++ L) R) := by
  induction t generalizing p s L with
  | zero =>
    cases s with
    | zero => simpa using sub_zero p 0 n L R
    | succ s => simpa using sub_positive p 0 n s L R
  | succ t ih =>
    cases s with
    | zero =>
      have h := (sub_zero p (t + 1) n L R).trans machine
        ((advance_sub p t n 0 L R).trans machine (ih (p + 1) 0 L))
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using h
    | succ s =>
      have h := (sub_positive p (t + 1) n s L R).trans machine
        ((advance_sub p t n s (0 :: L) R).trans machine (ih (p + 1) s (0 :: L)))
      simpa [Nat.add_assoc, Nat.add_comm 1 t, Nat.succ_eq_add_one, Nat.succ_min_succ,
        List.replicate_succ, replicate_cons] using h

/-- SUB followed by SHRINK for a genuine divisor of size at least two. -/
theorem sub_shrink (d n s : ℕ) (L R : List Bit) :
    Goes (subCfg 0 (d + 1) n s L R)
      (countCfg 0 n 0 d
        (ones (s - (d + 2)) ++ 0 :: (List.replicate (min s (d + 2)) 0 ++ L)) (0 :: R)) := by
  refine (sub_sweep (d + 1) 0 n s L R).trans machine ?_
  unfold advCfg
  simp only [Nat.zero_add]
  let K := ones (s - (d + 2)) ++ 0 :: (List.replicate (min s (d + 2)) 0 ++ L)
  change Goes (lcfg 23 (0 :: (ones (d + 2) ++ 0 :: (ones n ++ 0 :: K))) R) _
  lstep 14 0
  exact shrink_end d n _ R

/-- An entire divisor test, including COUNT, EXAMINE, SUB, and SHRINK. -/
theorem count_divisor (d n s : ℕ) (L R : List Bit) (h : d + 2 ∣ n) :
    Goes (countCfg 0 n 0 (d + 1) (ones s ++ 0 :: L) R)
      (countCfg 0 n 0 d
        (ones (s - (d + 2)) ++ 0 :: (List.replicate (min s (d + 2)) 0 ++ L)) (0 :: R)) := by
  obtain ⟨p, u, hlen, hp, hrun⟩ := count_divisibility n (d + 1) (ones s ++ 0 :: L) R
  have hp0 : p = 0 := hp.mpr h
  subst p
  have hu : u = d + 1 := by omega
  subst u
  refine hrun.trans machine ((examine_zero d _ R).trans machine ?_)
  exact sub_shrink d n s L R

end BBRank.OddPerfect43
