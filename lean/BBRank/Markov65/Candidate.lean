import BBRank.Markov65.InnerSearch
import BBRank.Markov65.Startup
import BBRank.Markov65.Underflow

/-! The actual A_CHECK candidate test: the initial shortened stride and all later full strides implement the lower-root predicate. The zero caller remains a different physical return, followed by mandatory round cleanup. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)
open Arithmetic (GapHit)

/-- Complete positive-A lower-root test with Q at least four. No arithmetic trace or source-call assumption replaces the packed execution. -/
theorem positive_candidate (q a g : ℕ) (h : Bit) (L R : List Bit)
    (hm : 4 * (a + 1) + 16 ≤ (q + 4) ^ 2) :
    Tested (GapHit (q + 4) (a + 1))
      (cfg 26 (0 :: (ones (q + 4) ++ 0 :: L)) (ones (a + 1) ++ 0 :: (zeros g ++ 1 :: h :: R)))
      (q + 4) (a + 1) g h L R := by
  apply Tested.of_reaches (inner_prepare (q + 2) a L _)
  by_cases hs : a < q + 2
  · refine Or.inr ⟨?_, ?_⟩
    · exact Arithmetic.gap_loop_miss (k := 0) (r := a + 1) hm (by omega) (by simp) (by omega)
        (by simp only [Arithmetic.stride, Nat.mul_zero, Nat.zero_add]; omega)
    · have hrun := inner_shortfall_run 1 (q + 2) 0 0 a g hs h L R
      simpa only [Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrun
  · have hfull := inner_units (q + 2) 1 0 0 (a - (q + 2)) L (zeros g ++ 1 :: h :: R)
    have had : a - (q + 2) + (q + 2) = a := by omega
    simp only [had, Nat.zero_add, show 1 + (q + 2) = q + 3 by omega] at hfull
    apply Tested.of_reaches hfull
    by_cases he : a = q + 2
    · subst a
      refine Or.inl ⟨⟨1, by omega, by simp⟩, ?_⟩
      have hh := inner_counted_hit (q + 1) 0 (q + 2) g (by omega) h L R
      simpa only [Nat.add_zero, Nat.sub_self, Nat.add_assoc] using hh
    · have har : 0 < a - (q + 2) := by omega
      have harest : a - (q + 2) - 1 + 1 = a - (q + 2) := by omega
      have hnext := inner_next_stride (q + 1) 0 (q + 2) (a - (q + 2) - 1) L (zeros g ++ 1 :: h :: R)
      rw [harest] at hnext
      apply Tested.of_reaches hnext
      have hm' : 4 * (a - (q + 2)) + 16 ≤ (q + 1 + 1) ^ 2 := by
        nlinarith only [hm, had]
      have hr := inner_search (q + 1) 2 (q + 2) (a - (q + 2)) g h L R har hm'
      have hp : GapHit (q + 4) (a + 1) ↔ GapHit (q + 2) (a - (q + 2)) := by
        rw [show q + 4 = (q + 2) + 2 by omega, Arithmetic.gapHit_step]
        simp [show q + 2 + 1 ≤ a + 1 by omega, show a + 1 - (q + 2 + 1) = a - (q + 2) by omega]
      have hab : q + 2 + (a - (q + 2)) + 1 = a + 1 := by omega
      rw [hab, show q + 1 + 2 + 1 = q + 4 by omega, show q + 1 + 1 = q + 2 by omega] at hr
      simpa only [Tested, ← hp] using hr

/-- The clean canonical positive candidate interface; arithmetic supplies the discriminant margin for every real outer-loop input. -/
theorem canonical_positive_candidate (z x a g : ℕ) (h : Bit)
    (hz : 2 ≤ z) (hx : 1 ≤ x) (hc : Arithmetic.Cutoff z x)
    (ha : Arithmetic.aval z x = a + 1) :
    Tested (GapHit (Arithmetic.qval z x) (Arithmetic.aval z x))
      (candidateCfg z (Arithmetic.qval z x) (Arithmetic.aval z x) g h)
      (Arithmetic.qval z x) (Arithmetic.aval z x) g h (ones z ++ [0]) [] := by
  have hq := Arithmetic.qval_ge_four hz hx
  have hm := Arithmetic.discriminant_margin hz hx hc
  have he : Arithmetic.qval z x - 4 + 4 = Arithmetic.qval z x := by omega
  have ht := positive_candidate (Arithmetic.qval z x - 4) a g h (ones z ++ [0]) [] (by simpa [he, ha] using hm)
  simpa only [he, ← ha, candidateCfg] using ht

/-- Canonical zero candidate: the first hit necessarily leaves this round after a genuine unbounded cleanup path. -/
theorem canonical_zero_first (z q g : ℕ) :
    Goes (candidateCfg (z + 1) (q + 1) 0 g 0)
      (cfg 49 (0 :: 0 :: (ones (z + 2) ++ [0])) (zeros q ++ 0 :: (zeros g ++ [1, 1]))) :=
  zero_hit_cleanup z q g [] []

theorem canonical_zero_second (z q g : ℕ) :
    HaltsFrom machine (candidateCfg z (q + 1) 0 g 1) := by
  simpa [candidateCfg, ones, List.replicate_succ] using
    zero_second_hit g (ones q ++ 0 :: (ones z ++ [0])) []

end BBRank.Markov65
