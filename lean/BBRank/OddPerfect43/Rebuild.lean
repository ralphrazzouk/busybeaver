import BBRank.OddPerfect43.Subtract

/-!
# NEXT: symbolic travelling-hole double copy

Each source visit appends two accumulator cells on the left and one counter cell on the right. Explicit blank padding permits arbitrary untouched contexts beyond the work space. No finite execution oracle is used.
-/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

/-- One NEXT visit: restore the source hole, add two to `S`, and one to the counter tail. -/
theorem rebuild_visit (a b c s : ℕ) (L R : List Bit) :
    Goes (cfg 32 (0 :: (ones a ++ 0 :: (ones s ++ 0 :: 0 :: L)))
        (ones b ++ 0 :: 0 :: (ones c ++ 0 :: R)))
      (cfg 31 (ones (a + 1) ++ 0 :: (ones (s + 2) ++ L))
        (ones b ++ 0 :: 0 :: (ones (c + 1) ++ R))) := by
  refine (scanR 32 1 (by row) b _ _).trans machine ?_
  rstep 33 0
  rstep 34 0
  refine (scanR 34 1 (by row) c _ _).trans machine ?_
  change Goes (lcfg 34 (0 :: (ones c ++ 0 :: 0 ::
    (ones b ++ 0 :: (ones a ++ 0 :: (ones s ++ 0 :: 0 :: L))))) R) _
  lstep 35 1
  refine (scanL 35 1 (by row) c _ _).trans machine ?_
  lstep 36 0
  lstep 37 0
  refine (scanL 37 1 (by row) b _ _).trans machine ?_
  lstep 38 0
  refine (scanL 38 1 (by row) a _ _).trans machine ?_
  lstep 39 0
  refine (scanL 39 1 (by row) s _ _).trans machine ?_
  lstep 40 1
  rstep 41 1
  simp only [ones_cons]
  change Goes (cfg 41 (1 :: L) (ones (s + 1) ++ 0 ::
    (ones a ++ 0 :: (ones b ++ 0 :: 0 :: (ones (c + 1) ++ R))))) _
  refine (scanR 41 1 (by row) (s + 1) _ _).trans machine ?_
  rstep 42 0
  refine (scanR 42 1 (by row) a _ _).trans machine ?_
  rstep 31 1
  simp only [ones_cons]
  done_run

/-- NEXT at the cell after the last restored source hole, with room for `b` more visits. -/
def rebuildCfg (a b c s : ℕ) (L R : List Bit) : Multi.Cfg 43 2 :=
  cfg 31 (ones a ++ 0 :: (ones s ++ (List.replicate (2 * b) 0 ++ L)))
    (ones b ++ 0 :: 0 :: (ones c ++ (List.replicate (b + 1) 0 ++ R)))

/-- One complete unbounded NEXT pass preserves the source and performs both copies. -/
theorem rebuild_run (b a c s : ℕ) (L R : List Bit) :
    Goes (rebuildCfg a b c s L R)
      (countCfg 0 (a + b) 0 (c + b) (ones (s + 2 * b) ++ L) R) := by
  induction b generalizing a c s with
  | zero =>
    unfold rebuildCfg countCfg
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate_zero, List.nil_append]
    change Goes (lcfg 31 (0 :: (ones a ++ 0 :: (ones s ++ L))) (0 :: (ones c ++ 0 :: R))) _
    lstep 15 0
    refine (scanL 15 1 (by row) a _ _).trans machine ?_
    rstep 1 0
    done_run
  | succ b ih =>
    unfold rebuildCfg
    rw [show 2 * (b + 1) = 2 * b + 2 by omega]
    simp only [List.replicate_succ, List.cons_append]
    rstep 32 0
    refine (rebuild_visit a b c s _ _).trans machine ?_
    have h := ih (a + 1) (c + 1) (s + 2)
    unfold rebuildCfg at h
    have he : s + 2 + 2 * b = s + 2 * (b + 1) := by omega
    simpa only [Nat.add_assoc, Nat.add_comm 1 b, he] using h

end BBRank.OddPerfect43
