import BBRank.Brocard51.Cleanup

/-! Both repaired inner-overshoot exits and the complete underflow loop, on the actual 51-state table. -/

namespace BBRank.Brocard51
open Multi Turing
open M51 (machine)

/-- RECOVER_Q fills Q, then NA restores the earlier hole before the ordinary cleanup. -/
theorem recover_Q (n h t v : ℕ) :
    Runs (cfg 50 (ones t ++ 0 :: (ones h ++ 0 :: ones n)) (0 :: ones (v + 1)))
      (cfg 35 [] (ones n ++ 0 :: (ones (h + t + v + 1) ++ [0]))) := by
  calc
    _ ~~ cfg 31 (ones h ++ 0 :: ones n) (0 :: (ones t ++ 1 :: ones (v + 1))) :=
      left_block 50 31 0 1 0 (by row) (by row) t _ _
    _ = cfg 31 (ones h ++ 0 :: ones n) (0 :: ones (t + v + 2)) := by
      rw [ones_push, ← ones_add, show t + 1 + (v + 1) = t + v + 2 from by omega]
    _ ~~ _ := by
      simpa only [show h + (t + v) + 1 = h + t + v + 1 from by omega] using prepare_multiply n h (t + v)

/-- HD sees the end blank immediately after filling P. -/
theorem inner_zero (n h t u : ℕ) :
    Runs (cfg 1 (ones h ++ 0 :: ones n) (ones (t + 1) ++ 0 :: (ones u ++ [0])))
      (cfg 35 [] (ones n ++ 0 :: (ones (h + t + u + 1) ++ [0]))) := by
  let L := ones h ++ 0 :: ones n
  calc
    _ = cfg 1 L (1 :: (ones t ++ 0 :: (ones u ++ [0, 0]))) := by
      simp only [L, ones_succ, show ([0, 0] : Bits) = [0] ++ [0] from rfl,
        ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 2 (0 :: L) (ones t ++ 0 :: (ones u ++ [0, 0])) := by tm_right
    _ ~~ cfg 2 (ones t ++ 0 :: L) (0 :: (ones u ++ [0, 0])) := scanR 2 (by row) t _ _
    _ ~~ cfg 3 (0 :: (ones t ++ 0 :: L)) (ones u ++ [0, 0]) := by tm_right
    _ ~~ cfg 3 (ones u ++ 0 :: (ones t ++ 0 :: L)) [0, 0] := scanR 3 (by row) u _ _
    _ ~~ cfg 4 (1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) [0] := by tm_right
    _ ~~ cfg 50 (ones t ++ 0 :: L) (0 :: (ones (u + 1) ++ [0])) := by
      simpa only [ones_succ, List.cons_append] using
        left_block 4 50 0 0 0 (by row) (by row) (u + 1) (ones t ++ 0 :: L) []
    _ = cfg 50 (ones t ++ 0 :: L) (0 :: ones (u + 1)) := by
      simp only [← List.cons_append, cfg_right_blank]
    _ ~~ _ := recover_Q n h t u

/-- HE sees the end blank after moving one cell beyond P. -/
theorem inner_one (n h t u : ℕ) :
    Runs (cfg 1 (ones h ++ 0 :: ones n) (ones (t + 1) ++ 0 :: (ones u ++ [0, 1])))
      (cfg 35 [] (ones n ++ 0 :: (ones (h + t + u + 2) ++ [0]))) := by
  let L := ones h ++ 0 :: ones n
  calc
    _ = cfg 1 L (1 :: (ones t ++ 0 :: (ones u ++ [0, 1, 0]))) := by
      simp only [L, ones_succ, show ([0, 1, 0] : Bits) = [0, 1] ++ [0] from rfl,
        ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 2 (0 :: L) (ones t ++ 0 :: (ones u ++ [0, 1, 0])) := by tm_right
    _ ~~ cfg 2 (ones t ++ 0 :: L) (0 :: (ones u ++ [0, 1, 0])) := scanR 2 (by row) t _ _
    _ ~~ cfg 3 (0 :: (ones t ++ 0 :: L)) (ones u ++ [0, 1, 0]) := by tm_right
    _ ~~ cfg 3 (ones u ++ 0 :: (ones t ++ 0 :: L)) [0, 1, 0] := scanR 3 (by row) u _ _
    _ ~~ cfg 4 (1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) [1, 0] := by tm_right
    _ ~~ cfg 5 (1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) [0] := by tm_right
    _ ~~ cfg 50 (ones t ++ 0 :: L) (0 :: (ones (u + 2) ++ [0])) := by
      simpa only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 5 50 0 0 0 (by row) (by row) (u + 2) (ones t ++ 0 :: L) []
    _ = cfg 50 (ones t ++ 0 :: L) (0 :: ones (u + 2)) := by
      simp only [← List.cons_append, cfg_right_blank]
    _ ~~ _ := by
      simpa only [show h + t + (u + 1) + 1 = h + t + u + 2 from by omega] using recover_Q n h t (u + 1)

/-- The final P advance has no available cells; the gap is nonempty. -/
theorem outer_zero (n t u : ℕ) :
    Runs (cfg 1 (ones t ++ 0 :: ones n) (0 :: (ones (u + 1) ++ [0])))
      (cfg 35 [] (ones n ++ 0 :: (ones (t + u + 1) ++ [0]))) := by
  calc
    _ = cfg 1 (ones t ++ 0 :: ones n) (0 :: (ones (u + 1) ++ [0, 0])) := by
      simp only [show ([0, 0] : Bits) = [0] ++ [0] from rfl,
        ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 8 (0 :: (ones t ++ 0 :: ones n)) (ones (u + 1) ++ [0, 0]) := by tm_right
    _ ~~ cfg 8 (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones n)) [0, 0] := scanR 8 (by row) (u + 1) _ _
    _ ~~ cfg 9 (1 :: (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones n))) [0] := by tm_right
    _ ~~ cfg 31 (ones t ++ 0 :: ones n) (0 :: (ones (u + 2) ++ [0])) := by
      simpa only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 9 31 0 0 0 (by row) (by row) (u + 2) (ones t ++ 0 :: ones n) []
    _ = cfg 31 (ones t ++ 0 :: ones n) (0 :: ones (u + 2)) := by
      simp only [← List.cons_append, cfg_right_blank]
    _ ~~ _ := prepare_multiply n t u

/-- Every underflow during a pass preserves all F ones for multiplication, including either repaired inner exit. -/
theorem underflow (n t : ℕ) : ∀ h u r, h ≤ u → 0 < h + t + u + r → r < 2 * t + 3 →
    Runs (cfg 1 (ones h ++ 0 :: ones n) (ones t ++ 0 :: (ones u ++ 0 :: ones r)))
      (cfg 35 [] (ones n ++ 0 :: (ones (h + t + u + r) ++ [0]))) := by
  induction t with
  | zero =>
    intro h u r hhu hf hr
    interval_cases r
    · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      simpa using outer_zero n h v
    · simpa using outer_one n h u
    · simpa using outer_two n h u
  | succ t ih =>
    intro h u r hhu hf hr
    by_cases hsmall : r < 2
    · interval_cases r
      · simpa only [ones_zero, Nat.add_zero, show h + (t + 1) + u = h + t + u + 1 from by omega] using inner_zero n h t u
      · simpa only [show h + (t + 1) + u + 1 = h + t + u + 2 from by omega] using inner_one n h t u
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      have hh := square_hole t u (ones h ++ 0 :: ones n) (ones s)
      have hi := ih (h + 1) (u + 2) s (by omega) (by omega) (by omega)
      have he : h + 1 + t + (u + 2) + s = h + (t + 1) + u + (s + 2) := by omega
      rw [he] at hi
      simpa only [show s + 2 = (s + 1) + 1 from rfl, ones_succ, List.cons_append] using hh.trans machine hi

end BBRank.Brocard51
