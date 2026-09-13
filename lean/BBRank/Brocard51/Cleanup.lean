import BBRank.Brocard51.Square

namespace BBRank.Brocard51

open Multi Turing
open M51 (machine)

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

/-- The exact-hit interface with implicit blank tape beyond the final three cells. -/
theorem exact_at_end (u : ℕ) (L : Bits) :
    Runs (cfg 1 L (0 :: (ones u ++ [0, 1, 1, 1])))
      (cfg 16 (ones (u + 3) ++ 0 :: L) [0]) := by
  simpa only [show ([0, 1, 1, 1, 0] : Bits) = [0, 1, 1, 1] ++ [0] from rfl,
    show ([0, 0] : Bits) = [0] ++ [0] from rfl,
    ← List.cons_append, ← List.append_assoc, cfg_right_blank] using square_exact u L []

end BBRank.Brocard51
