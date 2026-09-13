import BBRank.Brocard50.Boot
import BBRank.Brocard50.Overshoot

/-! Symbolic execution of the first five rounds of the immutable 50-state machine, connecting the blank-tape boot to the reachable inner-overshoot defect. -/

namespace BBRank.Brocard50

open Multi Turing
open M50 (machine)

/-- With no travelling hole remaining, NA fills Q and the cleanup reaches the correct multiplication layout. -/
theorem prepare_multiply (n t u : ℕ) :
    Runs (cfg 31 (ones t ++ 0 :: ones n) (0 :: ones (u + 2)))
      (cfg 35 [] (ones n ++ 0 :: (ones (t + u + 1) ++ [0]))) := by
  calc
    _ = cfg 31 (ones t ++ 0 :: ones n) (0 :: (ones (u + 2) ++ [0])) := by
      simp only [← List.cons_append, cfg_right_blank]
    _ ~~ cfg 32 (1 :: (ones t ++ 0 :: ones n)) (ones (u + 2) ++ [0]) := by tm_right
    _ ~~ cfg 32 (ones (u + 2) ++ 1 :: (ones t ++ 0 :: ones n)) [0] := scanR 32 (by row) (u + 2) _ _
    _ ~~ cfg 30 (1 :: (ones u ++ 1 :: (ones t ++ 0 :: ones n))) [1, 0] := by
      simp only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append]
      tm_left
    _ ~~ cfg 46 (ones u ++ 1 :: (ones t ++ 0 :: ones n)) [1, 0, 0] := by tm_left
    _ = cfg 46 (ones (u + 1 + t) ++ 0 :: ones n) [1, 0, 0] := by
      rw [ones_push, ← List.append_assoc, ← ones_add]
    _ ~~ cfg 33 (ones n) (0 :: (ones (u + 1 + t) ++ [0, 0, 0])) :=
      left_block 46 33 1 0 0 (by row) (by row) (u + 1 + t) (ones n) [0, 0]
    _ = cfg 33 (ones n ++ [0]) (0 :: (ones (u + 1 + t) ++ [0, 0, 0])) := by rw [cfg_left_blank]
    _ ~~ cfg 34 [] (0 :: (ones n ++ 0 :: (ones (u + 1 + t) ++ [0, 0, 0]))) :=
      left_block 33 34 0 0 0 (by row) (by row) n [] _
    _ ~~ cfg 35 [0] (ones n ++ 0 :: (ones (u + 1 + t) ++ [0, 0, 0])) := by tm_right
    _ = _ := by
      rw [show u + 1 + t = t + u + 1 from by omega]
      have hz : ([0, 0, 0] : Bits) = ([0] ++ [0]) ++ [0] := rfl
      rw [show cfg 35 [0] = cfg 35 [] from funext (fun R => cfg_left_blank 35 [] R)]
      simp only [hz, ← List.append_assoc, ← List.cons_append, cfg_right_blank]

/-- The final P advance overshoots with exactly one cell available. -/
theorem outer_one (n t u : ℕ) :
    Runs (cfg 1 (ones t ++ 0 :: ones n) (0 :: (ones u ++ [0, 1])))
      (cfg 35 [] (ones n ++ 0 :: (ones (t + u + 1) ++ [0]))) := by
  calc
    _ = cfg 1 (ones t ++ 0 :: ones n) (0 :: (ones u ++ [0, 1, 0])) := by
      simp only [show ([0, 1, 0] : Bits) = [0, 1] ++ [0] from rfl,
        ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 8 (0 :: (ones t ++ 0 :: ones n)) (ones u ++ [0, 1, 0]) := by tm_right
    _ ~~ cfg 8 (ones u ++ 0 :: (ones t ++ 0 :: ones n)) [0, 1, 0] := scanR 8 (by row) u _ _
    _ ~~ cfg 9 (1 :: (ones u ++ 0 :: (ones t ++ 0 :: ones n))) [1, 0] := by tm_right
    _ ~~ cfg 10 (1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: ones n))) [0] := by tm_right
    _ ~~ cfg 31 (ones t ++ 0 :: ones n) (0 :: (ones (u + 2) ++ [0])) := by
      simpa only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 10 31 0 0 0 (by row) (by row) (u + 2) (ones t ++ 0 :: ones n) []
    _ = cfg 31 (ones t ++ 0 :: ones n) (0 :: ones (u + 2)) := by
      simp only [← List.cons_append, cfg_right_blank]
    _ ~~ _ := prepare_multiply n t u

/-- The final P advance overshoots with exactly two cells available. -/
theorem outer_two (n t u : ℕ) :
    Runs (cfg 1 (ones t ++ 0 :: ones n) (0 :: (ones u ++ [0, 1, 1])))
      (cfg 35 [] (ones n ++ 0 :: (ones (t + u + 2) ++ [0]))) := by
  calc
    _ = cfg 1 (ones t ++ 0 :: ones n) (0 :: (ones u ++ [0, 1, 1, 0])) := by
      simp only [show ([0, 1, 1, 0] : Bits) = [0, 1, 1] ++ [0] from rfl,
        ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 8 (0 :: (ones t ++ 0 :: ones n)) (ones u ++ [0, 1, 1, 0]) := by tm_right
    _ ~~ cfg 8 (ones u ++ 0 :: (ones t ++ 0 :: ones n)) [0, 1, 1, 0] := scanR 8 (by row) u _ _
    _ ~~ cfg 9 (1 :: (ones u ++ 0 :: (ones t ++ 0 :: ones n))) [1, 1, 0] := by tm_right
    _ ~~ cfg 10 (1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: ones n))) [1, 0] := by tm_right
    _ ~~ cfg 11 (1 :: 1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: ones n))) [0] := by tm_right
    _ ~~ cfg 31 (ones t ++ 0 :: ones n) (0 :: (ones (u + 3) ++ [0])) := by
      simpa only [show u + 3 = ((u + 1) + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 11 31 0 0 0 (by row) (by row) (u + 3) (ones t ++ 0 :: ones n) []
    _ = cfg 31 (ones t ++ 0 :: ones n) (0 :: ones (u + 3)) := by
      simp only [← List.cons_append, cfg_right_blank]
    _ ~~ _ := by
      simpa only [show t + (u + 1) + 1 = t + u + 2 from by omega] using prepare_multiply n t (u + 1)

/-- The known n = 4 exact hit is rejected by the actual counter chain. R is arbitrary. -/
theorem guard_four (R : Bits) :
    Runs (cfg 18 (ones 4 ++ [0]) (0 :: R))
      (cfg 16 [0] (ones 4 ++ 0 :: R)) := by
  calc
    _ ~~ cfg 19 [1, 1, 1, 0] (1 :: 0 :: R) := by tm_left
    _ ~~ cfg 20 [1, 1, 0] (1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ cfg 21 [1, 0] (1 :: 1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ cfg 22 [0] (1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ cfg 23 [] (0 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ _ := by tm_right

/-- The known n = 5 exact hit is rejected by the actual counter chain. R is arbitrary. -/
theorem guard_five (R : Bits) :
    Runs (cfg 18 (ones 5 ++ [0]) (0 :: R))
      (cfg 16 [0] (ones 5 ++ 0 :: R)) := by
  calc
    _ ~~ cfg 19 [1, 1, 1, 1, 0] (1 :: 0 :: R) := by tm_left
    _ ~~ cfg 20 [1, 1, 1, 0] (1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ cfg 21 [1, 1, 0] (1 :: 1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ cfg 22 [1, 0] (1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ cfg 23 [0] (1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ cfg 24 [] (0 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
    _ ~~ _ := by tm_right

/-- Returning from a rejected exact hit restores P and reaches NA on Q. -/
theorem reject_return (m t u : ℕ) :
    Runs (cfg 16 [0] (ones (m + 1) ++ 0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0]))))
      (cfg 31 (ones t ++ 0 :: ones (m + 1)) (0 :: ones (u + 2))) := by
  calc
    _ = cfg 16 [0] (1 :: (ones m ++ 0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0, 0])))) := by
      simp only [ones_succ, show ([0, 0] : Bits) = [0] ++ [0] from rfl,
        ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 27 [1, 0] (ones m ++ 0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0, 0]))) := by tm_right
    _ ~~ cfg 27 (ones m ++ [1, 0]) (0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0, 0]))) := scanR 27 (by row) m _ _
    _ = cfg 27 (ones (m + 1)) (0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0, 0]))) := by
      rw [ones_push, cfg_left_blank]
    _ ~~ cfg 28 (0 :: ones (m + 1)) (ones t ++ 0 :: (ones (u + 1) ++ [0, 0])) := by tm_right
    _ ~~ cfg 28 (ones t ++ 0 :: ones (m + 1)) (0 :: (ones (u + 1) ++ [0, 0])) := scanR 28 (by row) t _ _
    _ ~~ cfg 29 (0 :: (ones t ++ 0 :: ones (m + 1))) (ones (u + 1) ++ [0, 0]) := by tm_right
    _ ~~ cfg 29 (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones (m + 1))) [0, 0] := scanR 29 (by row) (u + 1) _ _
    _ ~~ cfg 30 (1 :: (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones (m + 1)))) [0] := by tm_right
    _ ~~ cfg 31 (ones t ++ 0 :: ones (m + 1)) (0 :: (ones (u + 2) ++ [0])) := by
      simpa only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 30 31 0 0 0 (by row) (by row) (u + 2) (ones t ++ 0 :: ones (m + 1)) []
    _ = _ := by simp only [← List.cons_append, cfg_right_blank]

/-- The two exact hits needed before n = 6 return to the correct multiplication entry. -/
theorem exact_reject (n t u : ℕ) (hn : n = 4 ∨ n = 5) :
    Runs (cfg 16 (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones n)) [0])
      (cfg 35 [] (ones n ++ 0 :: (ones (t + u + 1) ++ [0]))) := by
  have hg : ∀ R, Runs (cfg 18 (ones n ++ [0]) (0 :: R)) (cfg 16 [0] (ones n ++ 0 :: R)) := by
    rcases hn with rfl | rfl
    · exact guard_four
    · exact guard_five
  have he : n = (n - 1) + 1 := by rcases hn with rfl | rfl <;> decide
  calc
    _ ~~ cfg 17 (ones t ++ 0 :: ones n) (0 :: (ones (u + 1) ++ [0])) :=
      left_block 16 17 0 0 0 (by row) (by row) (u + 1) _ []
    _ ~~ cfg 18 (ones n) (0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0]))) :=
      left_block 17 18 0 0 0 (by row) (by row) t _ _
    _ = cfg 18 (ones n ++ [0]) (0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0]))) := by rw [cfg_left_blank]
    _ ~~ cfg 16 [0] (ones n ++ 0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0]))) := hg _
    _ ~~ cfg 31 (ones t ++ 0 :: ones n) (0 :: ones (u + 2)) := by
      simpa only [← he] using reject_return (n - 1) t u
    _ ~~ _ := prepare_multiply n t u

/-- The exact-hit interface with implicit blank tape beyond the final three cells. -/
theorem exact_at_end (u : ℕ) (L : Bits) :
    Runs (cfg 1 L (0 :: (ones u ++ [0, 1, 1, 1])))
      (cfg 16 (ones (u + 3) ++ 0 :: L) [0]) := by
  simpa only [show ([0, 1, 1, 1, 0] : Bits) = [0, 1, 1, 1] ++ [0] from rfl,
    show ([0, 0] : Bits) = [0] ++ [0] from rfl,
    ← List.cons_append, ← List.append_assoc, cfg_right_blank] using square_exact u L []

theorem round_one :
    Runs (cfg 1 (0 :: ones 1) (0 :: 0 :: ones 1))
      (cfg 1 (0 :: ones 2) (0 :: 0 :: ones 2)) := by
  simpa only [List.append_nil] using (outer_one 1 0 0).trans machine (multiply 1 1 [])

theorem round_two :
    Runs (cfg 1 (0 :: ones 2) (0 :: 0 :: ones 2))
      (cfg 1 (0 :: ones 3) (0 :: 0 :: ones 6)) := by
  simpa only [List.append_nil] using (outer_two 2 0 0).trans machine (multiply 2 2 [])

theorem round_three :
    Runs (cfg 1 (0 :: ones 3) (0 :: 0 :: ones 6))
      (cfg 1 (0 :: ones 4) (0 :: 0 :: ones 24)) := by
  have h1 := square_passes 1 2 (ones 3)
  have h2 := square_holes 1 2 (0 :: ones 3) [1]
  have h3 := outer_one 3 1 4
  have h4 := multiply 3 6 []
  simpa only [List.append_nil] using ((h1.trans machine h2).trans machine h3).trans machine h4

theorem round_four :
    Runs (cfg 1 (0 :: ones 4) (0 :: 0 :: ones 24))
      (cfg 1 (0 :: ones 5) (0 :: 0 :: ones 120)) := by
  have h1 := square_passes 3 8 (ones 4)
  have h2 := square_holes 3 12 (0 :: ones 4) [1, 1, 1]
  have h3 := exact_at_end 18 (ones 3 ++ 0 :: ones 4)
  have h4 := exact_reject 4 3 20 (Or.inl rfl)
  have h5 := multiply 4 24 []
  simpa only [List.append_nil] using
    (((h1.trans machine h2).trans machine h3).trans machine h4).trans machine h5

theorem round_five :
    Runs (cfg 1 (0 :: ones 5) (0 :: 0 :: ones 120))
      (cfg 1 (0 :: ones 6) (0 :: 0 :: ones 720)) := by
  have h1 := square_passes 9 20 (ones 5)
  have h2 := square_holes 9 90 (0 :: ones 5) [1, 1, 1]
  have h3 := exact_at_end 108 (ones 9 ++ 0 :: ones 5)
  have h4 := exact_reject 5 9 110 (Or.inr rfl)
  have h5 := multiply 5 120 []
  simpa only [List.append_nil] using
    (((h1.trans machine h2).trans machine h3).trans machine h4).trans machine h5

/-- The previously conditional sixth-round seed is reachable from the actual blank tape. -/
theorem blank_reaches_sixth :
    Multi.ReachesM M50.machine (Multi.init (by decide : 0 < 50))
      (cfg 1 (0 :: ones 6) (0 :: 0 :: ones 720)) :=
  ((((boot.trans machine round_one).trans machine round_two).trans machine round_three).trans machine
    round_four).trans machine round_five

/-- The incorrect multiplication entry is reachable, without an abstract-seed assumption. -/
theorem blank_reaches_bad_multiply :
    Multi.ReachesM M50.machine (Multi.init (by decide : 0 < 50))
      (cfg 35 (0 :: ones 6) (ones 22 ++ 0 :: ones 697)) :=
  blank_reaches_sixth.trans machine sixth_round_bad_multiply

/-- Actual blank-tape reachability of the bad reset; this is not a claim about the Brocard halting equivalence. -/
theorem blank_reaches_bad_reset :
    Multi.ReachesM M50.machine (Multi.init (by decide : 0 < 50))
      (cfg 1 (0 :: (ones 23 ++ 0 :: ones 6)) (0 :: 0 :: ones 16031)) :=
  blank_reaches_sixth.trans machine sixth_round_bad_reset

end BBRank.Brocard50
