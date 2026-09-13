import BBRank.Brocard50.Square
import BBRank.Brocard50.Multiply

/-! The inner-overshoot path does not restore the travelling hole. The theorems below describe what the immutable 50-state table actually does, not what its builder intends. -/

namespace BBRank.Brocard50

open Multi Turing
open M50 (machine)

/-- On HE overshoot, NA fills Q, but the earlier travelling hole remains. NF/NG consequently find that hole and the original separator, not the separator and the blank left of n. -/
theorem inner_overshoot (h t u : ℕ) (L : Bits) :
    Runs (cfg 1 (ones h ++ 0 :: L) (ones (t + 1) ++ 0 :: (ones u ++ [0, 1])))
      (cfg 35 (0 :: L) (ones h ++ 0 :: ones (t + u + 1))) := by
  let A := ones h ++ 0 :: L
  calc
    _ = cfg 1 A (1 :: (ones t ++ 0 :: (ones u ++ [0, 1, 0]))) := by
      simp only [show ([0, 1, 0] : Bits) = [0, 1] ++ [0] from rfl,
        A, ones_succ, ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 2 (0 :: A) (ones t ++ 0 :: (ones u ++ [0, 1, 0])) := by tm_right
    _ ~~ cfg 2 (ones t ++ 0 :: A) (0 :: (ones u ++ [0, 1, 0])) := scanR 2 (by row) t _ _
    _ ~~ cfg 3 (0 :: (ones t ++ 0 :: A)) (ones u ++ [0, 1, 0]) := by tm_right
    _ ~~ cfg 3 (ones u ++ 0 :: (ones t ++ 0 :: A)) [0, 1, 0] := scanR 3 (by row) u _ _
    _ ~~ cfg 4 (1 :: (ones u ++ 0 :: (ones t ++ 0 :: A))) [1, 0] := by tm_right
    _ ~~ cfg 5 (1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: A))) [0] := by tm_right
    _ ~~ cfg 31 (ones t ++ 0 :: A) (0 :: (ones (u + 2) ++ [0])) := by
      simpa only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 5 31 0 0 0 (by row) (by row) (u + 2) (ones t ++ 0 :: A) []
    _ ~~ cfg 32 (1 :: (ones t ++ 0 :: A)) (ones (u + 2) ++ [0]) := by tm_right
    _ ~~ cfg 32 (ones (u + 2) ++ 1 :: (ones t ++ 0 :: A)) [0] := scanR 32 (by row) (u + 2) _ _
    _ ~~ cfg 30 (1 :: (ones u ++ 1 :: (ones t ++ 0 :: A))) [1, 0] := by
      simp only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append]
      tm_left
    _ ~~ cfg 46 (ones u ++ 1 :: (ones t ++ 0 :: A)) [1, 0, 0] := by tm_left
    _ = cfg 46 (ones (u + 1 + t) ++ 0 :: A) [1, 0, 0] := by
      rw [ones_push, ← List.append_assoc, ← ones_add]
    _ ~~ cfg 33 A (0 :: (ones (u + 1 + t) ++ [0, 0, 0])) :=
      left_block 46 33 1 0 0 (by row) (by row) (u + 1 + t) A [0, 0]
    _ ~~ cfg 34 L (0 :: (ones h ++ 0 :: (ones (u + 1 + t) ++ [0, 0, 0]))) :=
      left_block 33 34 0 0 0 (by row) (by row) h L _
    _ ~~ cfg 35 (0 :: L) (ones h ++ 0 :: (ones (u + 1 + t) ++ [0, 0, 0])) := by tm_right
    _ = _ := by
      have he : u + 1 + t = t + u + 1 := by omega
      rw [he]
      have hz : ([0, 0, 0] : Bits) = (([0] ++ [0]) ++ [0]) := rfl
      simp only [hz, ← List.append_assoc, ← List.cons_append, cfg_right_blank]

/-- A fresh round with the correct sixth factorial reaches the wrong multiplication entry. This is an instantiation of unbounded symbolic proofs, not a sampled run. -/
theorem sixth_round_bad_multiply :
    Runs (cfg 1 (0 :: ones 6) (0 :: 0 :: ones 720))
      (cfg 35 (0 :: ones 6) (ones 22 ++ 0 :: ones 697)) := by
  have h1 := square_passes 25 44 (ones 6)
  have h2 := square_holes_prefix 22 3 650 (0 :: ones 6) (ones 1)
  have h3 := inner_overshoot 22 2 694 (ones 6)
  have e : ones 44 ++ ones 1 = ones 45 := (ones_add 44 1).symm
  norm_num only at h1 h2 h3
  rw [e] at h2
  exact (h1.trans machine h2).trans machine h3

/-- The next reset has counter 23 and payload 16031, retaining the old six-cell block beyond an extra separator. It is not the intended seventh-factorial layout. -/
theorem sixth_round_bad_reset :
    Runs (cfg 1 (0 :: ones 6) (0 :: 0 :: ones 720))
      (cfg 1 (0 :: (ones 23 ++ 0 :: ones 6)) (0 :: 0 :: ones 16031)) := by
  have h := multiply 22 697 (0 :: ones 6)
  norm_num only at h
  have he : cfg 35 (0 :: ones 6) (ones 22 ++ 0 :: (ones 697 ++ [0])) =
      cfg 35 (0 :: ones 6) (ones 22 ++ 0 :: ones 697) := by
    simp only [← List.cons_append, ← List.append_assoc, cfg_right_blank]
  rw [he] at h
  exact sixth_round_bad_multiply.trans machine h

end BBRank.Brocard50
