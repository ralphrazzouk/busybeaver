import BBRank.Markov65.Growth

/-! Every failed positive-T growth pass reaches the next refill. These are unbounded runs, not an assumed failure continuation. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

private theorem shift_empty (s : State) (hs : s = 9 ∨ s = 10 ∨ s = 11)
    (z q : ℕ) (L R : List Bit) :
    Goes (lcfg s (0 :: (ones (q + 2) ++ 0 :: (ones z ++ 0 :: L))) R)
      (cfg 49 (0 :: 0 :: (ones (z + 1) ++ 1 :: L)) (zeros q ++ 0 :: R)) := by
  refine (goL (q' := 18) (w := 0) _ _ (by rcases hs with rfl | rfl | rfl <;> row65)).trans machine ?_
  exact abort_refill z q L (0 :: R)

/-- Underflow after zero, one, or two cells of a three-cell growth unit. -/
theorem grow_small_abort (i z q a : ℕ) (ha : a < 3) (L R : List Bit) :
    Goes (growCfg i (z + 1) (q + 1) a L R)
      (cfg 49 (0 :: 0 :: (ones (i + z + 2) ++ 0 :: L)) (zeros (q + a) ++ 0 :: R)) := by
  unfold growCfg
  rstep65 51 0
  refine (scanR 51 1 (by row65) z _ _).trans machine ?_
  rstep65 52 0
  rstep65 13 1
  refine (scanR 13 1 (by row65) q _ _).trans machine ?_
  rstep65 11 1
  have hj : ones (z + 1) ++ 1 :: (ones i ++ 0 :: L) = ones (i + z + 2) ++ 0 :: L := by
    simp only [ones, List.replicate_add, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append, List.append_assoc, replicate_cons]
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm z i]
    simp only [List.replicate_add, List.append_assoc]
  interval_cases a
  · simp only [ones_cons]
    change Goes (lcfg 11 (0 :: (ones (q + 2) ++ 0 :: (ones z ++ 0 :: (ones i ++ 0 :: L)))) R) _
    simpa only [hj, Nat.add_zero] using shift_empty 11 (by simp) z q (ones i ++ 0 :: L) R
  · rstep65 10 1
    simp only [ones_cons]
    change Goes (lcfg 10 (0 :: (ones (q + 3) ++ 0 :: (ones z ++ 0 :: (ones i ++ 0 :: L)))) R) _
    simpa only [hj] using shift_empty 10 (by simp) z (q + 1) (ones i ++ 0 :: L) R
  · rstep65 10 1
    rstep65 9 1
    simp only [ones_cons]
    change Goes (lcfg 9 (0 :: (ones (q + 4) ++ 0 :: (ones z ++ 0 :: (ones i ++ 0 :: L)))) R) _
    simpa only [hj] using shift_empty 9 (by simp) z (q + 2) (ones i ++ 0 :: L) R

theorem grow_suffix_abort (z : ℕ) : ∀ i q a (_ha : a < 3 * z) (L R : List Bit),
    Goes (growCfg i z (q + 1) a L R)
      (cfg 49 (0 :: 0 :: (ones (i + z + 1) ++ 0 :: L)) (zeros (q + a) ++ 0 :: R)) := by
  induction z with
  | zero => intro i q a ha; omega
  | succ z ih =>
    intro i q a ha L R
    by_cases hs : a < 3
    · exact grow_small_abort i z q a hs L R
    · have ha' : a - 3 < 3 * z := by omega
      have h1 := grow_three i z q (a - 3) L R
      have h2 := ih (i + 1) (q + 3) (a - 3) ha' L R
      have he : a - 3 + 3 = a := by omega
      rw [he] at h1
      have h := h1.trans machine h2
      have hq : q + 3 + (a - 3) = q + a := by omega
      simpa only [hq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- Strict underflow, including a=0 and equality at an intermediate unit, reaches the next refill with Z grown exactly once. -/
theorem growth_failure (z q a : ℕ) (ha : a < 3 * z + 1) (L R : List Bit) :
    Goes (cfg 15 (0 :: L) (ones (z + 1) ++ 0 :: (ones (q + 1) ++ 0 :: (ones a ++ 0 :: R))))
      (cfg 49 (0 :: 0 :: (ones (z + 2) ++ 0 :: L)) (zeros (q + a) ++ 0 :: R)) := by
  cases a with
  | zero => exact growth_zero_abort z q L R
  | succ a =>
    have h := (grow_first z (q + 1) a L R).trans machine
      (grow_suffix_abort z 1 (q + 1) a (by omega) L R)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

end BBRank.Markov65
