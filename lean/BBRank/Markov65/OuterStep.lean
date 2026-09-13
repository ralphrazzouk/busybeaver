import BBRank.Markov65.Candidate

/-! Physical outer updates, composed from the literal saturating pass and the positive-T growth proof. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

private theorem zeros_join (n m : ℕ) (R : List Bit) :
    zeros n ++ (zeros m ++ R) = zeros (m + n) ++ R := by
  rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]

/-- A successful complete outer update preserves the capacity marker, increases Q by T, and transfers the 2Q erased A cells into the capacity gap. -/
theorem advance_update (z q a g : ℕ) (h : Bit) (L R : List Bit) :
    Goes (cleanAdvance q (a + 2 * q + (3 * z + 1)) g h (ones (z + 1) ++ 0 :: L) R)
      (cfg 26 (0 :: (ones (q + (3 * z + 1)) ++ 0 :: (ones (z + 1) ++ 0 :: L)))
        (ones a ++ 0 :: (zeros (g + 2 * q) ++ 1 :: h :: R))) := by
  have hs := saturate_pass q (a + 2 * q + (3 * z + 1))
    (0 :: (ones (z + 1) ++ 0 :: L)) (zeros g ++ 1 :: h :: R)
  have hsub : a + 2 * q + (3 * z + 1) - 2 * q = a + (3 * z + 1) := by omega
  have hmin : min (a + 2 * q + (3 * z + 1)) (2 * q) = 2 * q := by omega
  rw [hsub, hmin, zeros_join] at hs
  refine hs.trans machine ?_
  refine (advance_to_growth (z + 1) q (a + (3 * z + 1)) L _).trans machine ?_
  exact growth_success z q a L _

/-- A failed outer update always reaches the next refill; the old flag and capacity survive unchanged. -/
theorem advance_underflow (z q a g : ℕ) (h : Bit) (L R : List Bit)
    (ha : a < 2 * (q + 1) + (3 * z + 1)) :
    Goes (cleanAdvance (q + 1) a g h (ones (z + 1) ++ 0 :: L) R)
      (cfg 49 (0 :: 0 :: (ones (z + 2) ++ 0 :: L)) (zeros (q + a + g + 1) ++ 1 :: h :: R)) := by
  have hs := saturate_pass (q + 1) a (0 :: (ones (z + 1) ++ 0 :: L)) (zeros g ++ 1 :: h :: R)
  refine hs.trans machine ?_
  refine (advance_to_growth (z + 1) (q + 1) (a - 2 * (q + 1)) L _).trans machine ?_
  have hf := growth_failure z q (a - 2 * (q + 1)) (by omega) L
    (zeros (min a (2 * (q + 1))) ++ (zeros g ++ 1 :: h :: R))
  have he : q + (a - 2 * (q + 1)) + 1 + min a (2 * (q + 1)) + g = q + a + g + 1 := by omega
  have hj : zeros (q + (a - 2 * (q + 1))) ++ 0 ::
      (zeros (min a (2 * (q + 1))) ++ (zeros g ++ 1 :: h :: R)) =
      zeros (q + a + g + 1) ++ 1 :: h :: R := by
    rw [zeros_cons]
    simp only [← List.append_assoc, ← List.replicate_add]
    rw [← Nat.add_assoc, he]
  simpa only [hj] using hf

end BBRank.Markov65
