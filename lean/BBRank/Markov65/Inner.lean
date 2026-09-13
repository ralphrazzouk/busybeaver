import BBRank.Markov65.Hit

/-! Actual decreasing-stride search geometry. There are two different Q holes during a unit: the travelling unit hole and the stride-boundary hole. A has one moving hole, not a copied block or a discriminant. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

/-- At INNER_UNIT, i Q cells precede the head, d remain before the stride hole, and s follow it. A has b restored cells before its moving hole and a unconsumed cells after it. -/
def innerCfg (i d s b a : ℕ) (L R : List Bit) : Multi.Cfg 65 2 :=
  cfg 39 (ones i ++ 0 :: L)
    (ones d ++ 0 :: (ones s ++ 0 :: (ones b ++ 0 :: (ones a ++ 0 :: R))))

/-- Positive candidate initialization: mark A's first cell and Q's last, then skip Q's first cell. -/
theorem inner_prepare (q a : ℕ) (L R : List Bit) :
    Goes (cfg 26 (0 :: (ones (q + 2) ++ 0 :: L)) (ones (a + 1) ++ 0 :: R))
      (innerCfg 1 q 0 0 a L R) := by
  change Goes (lcfg 26 (1 :: 0 :: 1 :: (ones (q + 1) ++ 0 :: L)) (ones a ++ 0 :: R)) _
  lstep65 25 0
  lstep65 24 0
  lstep65 23 0
  refine (scanL 23 1 (by row65) (q + 1) _ _).trans machine ?_
  rstep65 22 0
  rstep65 39 1
  done65

/-- A genuine unit consumes one A cell and restores its travelling Q hole. -/
theorem inner_unit_positive (i d s b a : ℕ) (L R : List Bit) :
    Goes (innerCfg i (d + 1) s b (a + 1) L R)
      (innerCfg (i + 1) d s (b + 1) a L R) := by
  unfold innerCfg
  change Goes (cfg 39 (ones i ++ 0 :: L)
    (1 :: (ones d ++ 0 :: (ones s ++ 0 :: (ones b ++ 0 :: 1 :: (ones a ++ 0 :: R)))))) _
  rstep65 34 0
  refine (scanR 34 1 (by row65) d _ _).trans machine ?_
  rstep65 33 0
  refine (scanR 33 1 (by row65) s _ _).trans machine ?_
  rstep65 32 0
  refine (scanR 32 1 (by row65) b _ _).trans machine ?_
  rstep65 31 1
  change Goes (lcfg 31 (1 :: 1 :: (ones b ++ 0 :: (ones s ++ 0 :: (ones d ++ 0 :: (ones i ++ 0 :: L)))))
    (ones a ++ 0 :: R)) _
  lstep65 30 0
  refine (scanL 30 1 (by row65) (b + 1) _ _).trans machine ?_
  lstep65 29 0
  refine (scanL 29 1 (by row65) s _ _).trans machine ?_
  lstep65 28 0
  refine (scanL 28 1 (by row65) d _ _).trans machine ?_
  rstep65 39 1
  done65

/-- If the remaining A suffix is empty during a unit, the actual failure tail restores both Q holes and all of A. -/
theorem inner_unit_shortfall (i d s b : ℕ) (L R : List Bit) :
    Goes (innerCfg i (d + 1) s b 0 L R)
      (cfg 6 (0 :: L) (ones (i + d + s + 2) ++ 0 :: (ones (b + 1) ++ 0 :: R))) := by
  unfold innerCfg
  change Goes (cfg 39 (ones i ++ 0 :: L)
    (1 :: (ones d ++ 0 :: (ones s ++ 0 :: (ones b ++ 0 :: 0 :: R))))) _
  rstep65 34 0
  refine (scanR 34 1 (by row65) d _ _).trans machine ?_
  rstep65 33 0
  refine (scanR 33 1 (by row65) s _ _).trans machine ?_
  rstep65 32 0
  refine (scanR 32 1 (by row65) b _ _).trans machine ?_
  rstep65 31 1
  change Goes (lcfg 31 (0 :: 1 :: (ones b ++ 0 :: (ones s ++ 0 :: (ones d ++ 0 :: (ones i ++ 0 :: L))))) R) _
  lstep65 46 0
  lstep65 44 1
  refine (scanL 44 1 (by row65) b _ _).trans machine ?_
  lstep65 43 0
  refine (scanL 43 1 (by row65) s _ _).trans machine ?_
  lstep65 42 1
  refine (scanL 42 1 (by row65) d _ _).trans machine ?_
  lstep65 20 1
  refine (scanL 20 1 (by row65) i _ _).trans machine ?_
  rstep65 6 0
  have hj : ones i ++ 1 :: (ones d ++ 1 :: (ones s ++ 0 :: (ones b ++ 1 :: 0 :: R))) =
      ones (i + d + s + 2) ++ 0 :: (ones (b + 1) ++ 0 :: R) := by
    simp only [ones, List.replicate_add, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append, List.append_assoc, replicate_cons]
  simpa only [hj, List.tail_cons] using
    (ReachesM.refl machine (cfg 6 (0 :: L)
      (ones i ++ 1 :: (ones d ++ 1 :: (ones s ++ 0 :: (ones b ++ 1 :: 0 :: R))))))

/-- An arbitrary number of successful units, with a real transition path for each unit. -/
theorem inner_units (d : ℕ) : ∀ i s b a (L R : List Bit),
    Goes (innerCfg i d s b (a + d) L R) (innerCfg (i + d) 0 s (b + d) a L R) := by
  induction d with
  | zero => intro i s b a L R; simpa using ReachesM.refl machine (innerCfg i 0 s b a L R)
  | succ d ih =>
    intro i s b a L R
    have h := (inner_unit_positive i d s b (a + d) L R).trans machine
      (ih (i + 1) s (b + 1) a L R)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- The next stride moves its boundary hole two cells left, without consuming another A cell. The explicit i+2 hypothesis is the pointer-separation obligation required from arithmetic. -/
theorem inner_next_stride (i s b a : ℕ) (L R : List Bit) :
    Goes (innerCfg (i + 2) 0 s b (a + 1) L R)
      (innerCfg 0 i (s + 2) b (a + 1) L R) := by
  unfold innerCfg
  change Goes (lcfg 39 (0 :: 1 :: 1 :: (ones i ++ 0 :: L))
    (ones s ++ 0 :: (ones b ++ 0 :: 1 :: (ones a ++ 0 :: R)))) _
  lstep65 38 1
  lstep65 37 1
  rstep65 36 0
  refine (scanR 36 1 (by row65) (s + 2) _ _).trans machine ?_
  rstep65 35 0
  refine (scanR 35 1 (by row65) b _ _).trans machine ?_
  rstep65 38 0
  change Goes (lcfg 38 (1 :: 0 :: (ones b ++ 0 :: (ones (s + 2) ++ 0 :: (ones i ++ 0 :: L))))
    (ones a ++ 0 :: R)) _
  lstep65 37 1
  lstep65 41 0
  refine (scanL 41 1 (by row65) b _ _).trans machine ?_
  lstep65 40 0
  refine (scanL 40 1 (by row65) (s + 2) _ _).trans machine ?_
  lstep65 21 0
  refine (scanL 21 1 (by row65) i _ _).trans machine ?_
  rstep65 39 0
  done65

/-- Exact exhaustion at a stride boundary restores A's last cell and invokes the ordinary SEEK_HIT caller with only the new stride hole left. -/
theorem inner_stride_hit (i s b : ℕ) (L R : List Bit) :
    Goes (innerCfg (i + 2) 0 s b 0 L R)
      (cfg 59 (ones (b + 1) ++ 0 :: (ones (s + 2) ++ 0 :: (ones i ++ 0 :: L))) (0 :: R)) := by
  unfold innerCfg
  change Goes (lcfg 39 (0 :: 1 :: 1 :: (ones i ++ 0 :: L))
    (ones s ++ 0 :: (ones b ++ 0 :: 0 :: R))) _
  lstep65 38 1
  lstep65 37 1
  rstep65 36 0
  refine (scanR 36 1 (by row65) (s + 2) _ _).trans machine ?_
  rstep65 35 0
  refine (scanR 35 1 (by row65) b _ _).trans machine ?_
  rstep65 38 0
  change Goes (lcfg 38 (0 :: 0 :: (ones b ++ 0 :: (ones (s + 2) ++ 0 :: (ones i ++ 0 :: L)))) R) _
  lstep65 46 0
  rstep65 59 1
  done65

end BBRank.Markov65
