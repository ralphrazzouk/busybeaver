import BBRank.Markov65.Boot
import BBRank.Markov65.Growth

/-! Capacity reconstruction and its separate caller of packed HIT/0. New marker and flag cells are explicitly blank; no unreachable-row mask is assumed. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

def extendCfg (i z a : ℕ) (h : Bit) (L R : List Bit) : Multi.Cfg 65 2 :=
  cfg 16 (ones i ++ 0 :: L) (ones z ++ 0 :: 0 :: (ones a ++ 0 :: 1 :: h :: R))

/-- Refill uses the A_CHECK/1 packed row in its capacity-reconstruction context, then takes the actual mode-zero dispatch. -/
theorem refill_prepare (z a : ℕ) (h : Bit) (L R : List Bit) :
    Goes (cfg 49 (0 :: 0 :: (ones z ++ 0 :: L)) (zeros (a + 1) ++ 1 :: h :: R))
      (extendCfg 0 z a h L R) := by
  refine (refill_span (a + 1) _ _).trans machine ?_
  lstep65 25 0
  refine (scanL 25 1 (by row65) a _ _).trans machine ?_
  lstep65 24 0
  lstep65 50 0
  refine (scanL 50 1 (by row65) z _ _).trans machine ?_
  rstep65 16 0
  done65

/-- One extension unit clears either old flag, moves capacity two cells right, and returns by the cleared-zero branch of EXT_BACK_GAP. -/
theorem extend_unit (i z a : ℕ) (h : Bit) (L R : List Bit) :
    Goes (extendCfg i (z + 1) a h L (0 :: 0 :: R))
      (extendCfg (i + 1) z (a + 2) 0 L R) := by
  unfold extendCfg
  rstep65 51 0
  refine (scanR 51 1 (by row65) z _ _).trans machine ?_
  rstep65 52 0
  rstep65 0 0
  refine (scanR 0 1 (by row65) a _ _).trans machine ?_
  rstep65 53 1
  rstep65 54 1
  refine (goR (q' := 47) (w := 0) _ _ (by fin_cases h <;> row65)).trans machine ?_
  change Goes (lcfg 47 (0 :: 0 :: 1 :: 1 :: (ones a ++ 0 :: 0 :: (ones z ++ 0 :: (ones i ++ 0 :: L)))) (0 :: R)) _
  lstep65 55 1
  lstep65 56 0
  refine (scanL 56 1 (by row65) (a + 2) _ _).trans machine ?_
  lstep65 8 0
  lstep65 7 0
  refine (scanL 7 1 (by row65) z _ _).trans machine ?_
  rstep65 16 1
  done65

/-- Unbounded extension with the free-space requirement stated as an explicit blank suffix. -/
theorem extend_suffix (z : ℕ) : ∀ i a (L R : List Bit),
    Goes (extendCfg i z a 0 L (zeros (2 * z) ++ R))
      (extendCfg (i + z) 0 (a + 2 * z) 0 L R) := by
  induction z with
  | zero => intro i a L R; simpa using ReachesM.refl machine (extendCfg i 0 a 0 L R)
  | succ z ih =>
    intro i a L R
    have h := (extend_unit i z a 0 L (zeros (2 * z) ++ R)).trans machine (ih (i + 1) (a + 2) L R)
    have hz : 2 * (z + 1) = 2 * z + 2 := by omega
    have ht : zeros (2 * (z + 1)) ++ R = 0 :: 0 :: (zeros (2 * z) ++ R) := by rw [hz]; rfl
    rw [ht]
    simpa only [hz, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- A nonempty extension pass clears the flag even when the preceding round ended with h=1. -/
theorem extend_pass (z a : ℕ) (h : Bit) (L R : List Bit) :
    Goes (extendCfg 0 (z + 1) a h L (zeros (2 * (z + 1)) ++ R))
      (extendCfg (z + 1) 0 (a + 2 * (z + 1)) 0 L R) := by
  have hrun := (extend_unit 0 z a h L (zeros (2 * z) ++ R)).trans machine
    (extend_suffix z 1 (a + 2) L R)
  have hz : 2 * (z + 1) = 2 * z + 2 := by omega
  have ht : zeros (2 * (z + 1)) ++ R = 0 :: 0 :: (zeros (2 * z) ++ R) := by rw [hz]; rfl
  rw [ht]
  simpa only [hz, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrun

/-- The completed capacity pass dispatches to GROW_FIRST with Q=0, not to a hit test. -/
theorem extend_finish (z a : ℕ) (h : Bit) (L R : List Bit) :
    Goes (extendCfg z 0 a h L R)
      (cfg 15 (0 :: L) (ones z ++ 0 :: 0 :: (ones a ++ 0 :: 1 :: h :: R))) := by
  unfold extendCfg
  rstep65 57 0
  change Goes (lcfg 57 (0 :: 0 :: (ones z ++ 0 :: L)) (ones a ++ 0 :: 1 :: h :: R)) _
  lstep65 58 0
  lstep65 1 0
  refine (scanL 1 1 (by row65) z _ _).trans machine ?_
  rstep65 15 0
  done65

/-- Full reconstruction and extension, for an arbitrary nonempty Z block and either incoming flag. -/
theorem reconstruct (z a : ℕ) (h : Bit) (L R : List Bit) :
    Goes (cfg 49 (0 :: 0 :: (ones (z + 1) ++ 0 :: L))
        (zeros (a + 1) ++ 1 :: h :: (zeros (2 * (z + 1)) ++ R)))
      (cfg 15 (0 :: L) (ones (z + 1) ++ 0 :: 0 :: (ones (a + 2 * (z + 1)) ++ 0 :: 1 :: 0 :: R))) := by
  exact (refill_prepare (z + 1) a h L _).trans machine
    ((extend_pass z a h L R).trans machine (extend_finish (z + 1) (a + 2 * (z + 1)) 0 L R))

end BBRank.Markov65
