import BBRank.Markov65.Saturate
import BBRank.Markov65.Hit

/-! Positive-T separator growth and the actual underflow cleanup. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

def growCfg (i z q a : ℕ) (L R : List Bit) : Multi.Cfg 65 2 :=
  cfg 16 (ones i ++ 0 :: L) (ones z ++ 0 :: (ones q ++ 0 :: (ones a ++ 0 :: R)))

/-- ADVANCE on the Q/A separator really returns through both unary blocks before growth. -/
theorem advance_to_growth (z q a : ℕ) (L R : List Bit) :
    Goes (cfg 6 (ones q ++ 0 :: (ones z ++ 0 :: L)) (0 :: (ones a ++ 0 :: R)))
      (cfg 15 (0 :: L) (ones z ++ 0 :: (ones q ++ 0 :: (ones a ++ 0 :: R)))) := by
  change Goes (lcfg 6 (0 :: (ones q ++ 0 :: (ones z ++ 0 :: L))) (ones a ++ 0 :: R)) _
  lstep65 4 0
  refine (scanL 4 1 (by row65) q _ _).trans machine ?_
  lstep65 1 0
  refine (scanL 1 1 (by row65) z _ _).trans machine ?_
  rstep65 15 0
  done65

/-- The first Z unit grows Q by one and consumes one A cell. -/
theorem grow_first (z q a : ℕ) (L R : List Bit) :
    Goes (cfg 15 (0 :: L) (ones (z + 1) ++ 0 :: (ones q ++ 0 :: (ones (a + 1) ++ 0 :: R))))
      (growCfg 1 z (q + 1) a L R) := by
  rstep65 14 0
  refine (scanR 14 1 (by row65) z _ _).trans machine ?_
  rstep65 12 0
  refine (scanR 12 1 (by row65) q _ _).trans machine ?_
  rstep65 9 1
  change Goes (lcfg 9 (1 :: 1 :: (ones q ++ 0 :: (ones z ++ 0 :: 0 :: L))) (ones a ++ 0 :: R)) _
  lstep65 8 0
  refine (scanL 8 1 (by row65) (q + 1) _ _).trans machine ?_
  lstep65 7 0
  refine (scanL 7 1 (by row65) z _ _).trans machine ?_
  rstep65 16 1
  done65

/-- Every remaining Z unit grows Q by three and consumes three A cells. -/
theorem grow_three (i z q a : ℕ) (L R : List Bit) :
    Goes (growCfg i (z + 1) (q + 1) (a + 3) L R)
      (growCfg (i + 1) z (q + 4) a L R) := by
  unfold growCfg
  rstep65 51 0
  refine (scanR 51 1 (by row65) z _ _).trans machine ?_
  rstep65 52 0
  rstep65 13 1
  refine (scanR 13 1 (by row65) q _ _).trans machine ?_
  rstep65 11 1
  rstep65 10 1
  rstep65 9 1
  simp only [ones_cons]
  change Goes (lcfg 9 (1 :: 1 :: 1 :: 1 :: (ones (q + 1) ++ 0 :: (ones z ++ 0 :: (ones i ++ 0 :: L))))
    (ones a ++ 0 :: R)) _
  lstep65 8 0
  refine (scanL 8 1 (by row65) (q + 4) _ _).trans machine ?_
  lstep65 7 0
  refine (scanL 7 1 (by row65) z _ _).trans machine ?_
  rstep65 16 1
  done65

/-- An unbounded successful growth suffix; every unit is implemented by real scans. -/
theorem grow_suffix (z : ℕ) : ∀ i q a (L R : List Bit),
    Goes (growCfg i z (q + 1) (a + 3 * z) L R)
      (growCfg (i + z) 0 (q + 1 + 3 * z) a L R) := by
  induction z with
  | zero => intro i q a L R; simpa using ReachesM.refl machine (growCfg i 0 (q + 1) a L R)
  | succ z ih =>
    intro i q a L R
    have h := (grow_three i z q (a + 3 * z) L R).trans machine (ih (i + 1) (q + 3) a L R)
    convert h using 1; congr 1 <;> omega

/-- Successful positive-Q dispatch reaches A_CHECK exactly on A's first cell. -/
theorem grow_finish (z q a : ℕ) (L R : List Bit) :
    Goes (growCfg z 0 (q + 1) a L R)
      (cfg 26 (0 :: (ones (q + 1) ++ 0 :: (ones z ++ 0 :: L))) (ones a ++ 0 :: R)) := by
  unfold growCfg
  rstep65 57 0
  rstep65 27 1
  refine (scanR 27 1 (by row65) q _ _).trans machine ?_
  rstep65 26 0
  simpa only [ones_cons] using ReachesM.refl machine
    (cfg 26 (0 :: (ones q ++ 1 :: 0 :: (ones z ++ 0 :: L))) (ones a ++ 0 :: R))

/-- Full positive-T growth for z+1 Z cells: T = 3z+1. -/
theorem growth_success (z q a : ℕ) (L R : List Bit) :
    Goes (cfg 15 (0 :: L) (ones (z + 1) ++ 0 :: (ones q ++ 0 :: (ones (a + (3 * z + 1)) ++ 0 :: R))))
      (cfg 26 (0 :: (ones (q + (3 * z + 1)) ++ 0 :: (ones (z + 1) ++ 0 :: L))) (ones a ++ 0 :: R)) := by
  have h1 := grow_first z q (a + 3 * z) L R
  have h2 := grow_suffix z 1 q a L R
  have h3 := grow_finish (1 + z) (q + 3 * z) a L R
  have he : q + 1 + 3 * z = q + 3 * z + 1 := by omega
  rw [he] at h2
  have h := h1.trans machine (h2.trans machine h3)
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- Cleanup erases an arbitrary growing Q run, restores the current Z hole, adds the old separator to Z, and reaches REFILL after two blank separators. -/
theorem abort_refill (z q : ℕ) (L R : List Bit) :
    Goes (lcfg 18 (ones (q + 2) ++ 0 :: (ones z ++ 0 :: L)) R)
      (cfg 49 (0 :: 0 :: (ones (z + 1) ++ 1 :: L)) (zeros q ++ R)) := by
  refine (sweepL 18 1 0 (by row65) (q + 2) _ _).trans machine ?_
  lstep65 17 1
  refine (scanL 17 1 (by row65) z _ _).trans machine ?_
  rstep65 19 1
  have hz : ones z ++ 1 :: (zeros (q + 2) ++ R) = ones (z + 1) ++ (0 :: 0 :: (zeros q ++ R)) := by
    rw [ones_cons]
    rfl
  rw [hz]
  refine (scanR 19 1 (by row65) (z + 1) _ _).trans machine ?_
  rstep65 48 0
  rstep65 49 0
  done65

/-- Empty A underflows on the first positive-T unit. The old capacity marker is in R and cannot be touched. -/
theorem growth_zero_abort (z q : ℕ) (L R : List Bit) :
    Goes (cfg 15 (0 :: L) (ones (z + 1) ++ 0 :: (ones (q + 1) ++ 0 :: 0 :: R)))
      (cfg 49 (0 :: 0 :: (ones (z + 2) ++ 0 :: L)) (zeros q ++ 0 :: R)) := by
  rstep65 14 0
  refine (scanR 14 1 (by row65) z _ _).trans machine ?_
  rstep65 12 0
  refine (scanR 12 1 (by row65) (q + 1) _ _).trans machine ?_
  rstep65 9 1
  change Goes (lcfg 9 (0 :: 1 :: (ones (q + 1) ++ 0 :: (ones z ++ 0 :: 0 :: L))) R) _
  lstep65 18 0
  have h := abort_refill z q (0 :: L) (0 :: R)
  simpa only [ones_cons] using h

/-- The zero first-hit return is followed by mandatory cleanup, not another candidate observation. -/
theorem zero_hit_cleanup (z q g : ℕ) (L R : List Bit) :
    Goes (cfg 26 (0 :: (ones (q + 1) ++ 0 :: (ones (z + 1) ++ 0 :: L)))
        (0 :: (zeros g ++ 1 :: 0 :: R)))
      (cfg 49 (0 :: 0 :: (ones (z + 2) ++ 0 :: L)) (zeros q ++ 0 :: (zeros g ++ 1 :: 1 :: R))) := by
  refine (zero_first_hit g (ones q ++ 0 :: (ones (z + 1) ++ 0 :: L)) R).trans machine ?_
  refine (advance_to_growth (z + 1) (q + 1) 0 L _).trans machine ?_
  exact growth_zero_abort z q L _

end BBRank.Markov65
