import BBRank.Brocard50.Basic

/-! The two-pointer square-test loop, proved on the merged 50-state table rather than on the unmerged builder. -/

namespace BBRank.Brocard50

open Multi Turing
open M50 (machine)

/-- One travelling Q-hole moves P two cells right and restores the hole. Both intervening blocks are unbounded. -/
theorem square_hole (t u : ℕ) (L R : Bits) :
    Runs (cfg 1 L (ones (t + 1) ++ 0 :: (ones u ++ 0 :: 1 :: 1 :: R)))
      (cfg 1 (1 :: L) (ones t ++ 0 :: (ones (u + 2) ++ 0 :: R))) := by
  calc
    _ = cfg 1 L (1 :: (ones t ++ 0 :: (ones u ++ 0 :: 1 :: 1 :: R))) := by rw [ones_succ]; rfl
    _ ~~ cfg 2 (0 :: L) (ones t ++ 0 :: (ones u ++ 0 :: 1 :: 1 :: R)) := by tm_right
    _ ~~ cfg 2 (ones t ++ 0 :: L) (0 :: (ones u ++ 0 :: 1 :: 1 :: R)) := scanR 2 (by row) t _ _
    _ ~~ cfg 3 (0 :: (ones t ++ 0 :: L)) (ones u ++ 0 :: 1 :: 1 :: R) := by tm_right
    _ ~~ cfg 3 (ones u ++ 0 :: (ones t ++ 0 :: L)) (0 :: 1 :: 1 :: R) := scanR 3 (by row) u _ _
    _ ~~ cfg 4 (1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) (1 :: 1 :: R) := by tm_right
    _ ~~ cfg 5 (1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) (1 :: R) := by tm_right
    _ ~~ cfg 6 (ones t ++ 0 :: L) (0 :: (ones (u + 2) ++ 0 :: R)) := by
      simpa only [show u + 2 = (u + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 5 6 1 0 0 (by row) (by row) (u + 2) (ones t ++ 0 :: L) R
    _ ~~ cfg 7 L (0 :: (ones t ++ 0 :: (ones (u + 2) ++ 0 :: R))) :=
      left_block 6 7 0 0 0 (by row) (by row) t L _
    _ ~~ _ := by tm_right

/-- All `t` travelling holes: P advances exactly `2*t`, with arbitrary data outside the displayed interval. -/
theorem square_holes (t u : ℕ) (L R : Bits) :
    Runs (cfg 1 L (ones t ++ 0 :: (ones u ++ 0 :: (ones (2 * t) ++ R))))
      (cfg 1 (ones t ++ L) (0 :: (ones (u + 2 * t) ++ 0 :: R))) := by
  induction t generalizing u L with
  | zero => simpa using ReachesM.refl machine (cfg 1 L (0 :: (ones u ++ 0 :: R)))
  | succ t ih =>
    have ht : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    have h := square_hole t u L (ones (2 * t) ++ R)
    have hi := ih (u + 2) (1 :: L)
    have he : u + 2 + 2 * t = u + 2 * (t + 1) := by omega
    simpa only [ht, ones_succ, List.cons_append, ones_push, he] using h.trans machine hi

/-- The final three-cell P advance, including the exact-hit branch at the end blank. -/
theorem square_exact (u : ℕ) (L R : Bits) :
    Runs (cfg 1 L (0 :: (ones u ++ 0 :: 1 :: 1 :: 1 :: 0 :: R)))
      (cfg 16 (ones (u + 3) ++ 0 :: L) (0 :: 0 :: R)) := by
  calc
    _ ~~ cfg 8 (0 :: L) (ones u ++ 0 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_right
    _ ~~ cfg 8 (ones u ++ 0 :: L) (0 :: 1 :: 1 :: 1 :: 0 :: R) := scanR 8 (by row) u _ _
    _ ~~ cfg 9 (1 :: (ones u ++ 0 :: L)) (1 :: 1 :: 1 :: 0 :: R) := by tm_right
    _ ~~ cfg 10 (1 :: 1 :: (ones u ++ 0 :: L)) (1 :: 1 :: 0 :: R) := by tm_right
    _ ~~ cfg 11 (1 :: 1 :: 1 :: (ones u ++ 0 :: L)) (1 :: 0 :: R) := by tm_right
    _ ~~ cfg 12 (0 :: 1 :: 1 :: 1 :: (ones u ++ 0 :: L)) (0 :: R) := by tm_right
    _ ~~ cfg 16 (1 :: 1 :: 1 :: (ones u ++ 0 :: L)) (0 :: 0 :: R) := by tm_left
    _ = _ := by simp only [show u + 3 = ((u + 1) + 1) + 1 from rfl, ones_succ, List.cons_append]

/-- On a nonexact pass, the shared QA/QC state is entered first on 0 and then on 1; Q advances and the head returns to the block start. -/
theorem square_next (t u : ℕ) (L R : Bits) :
    Runs (cfg 1 (ones t ++ 0 :: L) (0 :: (ones u ++ 0 :: 1 :: 1 :: 1 :: 1 :: R)))
      (cfg 1 (0 :: L) (ones (t + 1) ++ 0 :: (ones (u + 2) ++ 0 :: 1 :: R))) := by
  calc
    _ ~~ cfg 8 (0 :: (ones t ++ 0 :: L)) (ones u ++ 0 :: 1 :: 1 :: 1 :: 1 :: R) := by tm_right
    _ ~~ cfg 8 (ones u ++ 0 :: (ones t ++ 0 :: L)) (0 :: 1 :: 1 :: 1 :: 1 :: R) := scanR 8 (by row) u _ _
    _ ~~ cfg 9 (1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) (1 :: 1 :: 1 :: 1 :: R) := by tm_right
    _ ~~ cfg 10 (1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) (1 :: 1 :: 1 :: R) := by tm_right
    _ ~~ cfg 11 (1 :: 1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) (1 :: 1 :: R) := by tm_right
    _ ~~ cfg 12 (0 :: 1 :: 1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) (1 :: R) := by tm_right
    _ ~~ cfg 13 (1 :: 1 :: 1 :: (ones u ++ 0 :: (ones t ++ 0 :: L))) (0 :: 1 :: R) := by tm_left
    _ ~~ cfg 14 (ones t ++ 0 :: L) (0 :: (ones (u + 3) ++ 0 :: 1 :: R)) := by
      simpa only [show u + 3 = ((u + 1) + 1) + 1 from rfl, ones_succ, List.cons_append] using
        left_block 13 14 0 0 0 (by row) (by row) (u + 3) (ones t ++ 0 :: L) (1 :: R)
    _ ~~ cfg 13 (1 :: (ones t ++ 0 :: L)) (1 :: (ones (u + 2) ++ 0 :: 1 :: R)) := by
      rw [show u + 3 = (u + 2) + 1 from rfl, ones_succ, List.cons_append]
      tm_right
    _ ~~ cfg 15 L (0 :: (ones (t + 1) ++ 0 :: (ones (u + 2) ++ 0 :: 1 :: R))) := by
      simpa only [ones_succ, List.cons_append] using
        left_block 13 15 1 0 0 (by row) (by row) (t + 1) L (ones (u + 2) ++ 0 :: 1 :: R)
    _ ~~ _ := by tm_right

/-- A complete nonexact square pass: consume the odd increment `2*t+3` and advance Q. -/
theorem square_pass (t u r : ℕ) (L : Bits) :
    Runs (cfg 1 (0 :: L) (ones t ++ 0 :: (ones u ++ 0 :: ones (2 * t + 4 + r))))
      (cfg 1 (0 :: L) (ones (t + 1) ++ 0 :: (ones (u + 2 * t + 2) ++ 0 :: ones (r + 1)))) := by
  have hh := square_holes t u (0 :: L) (1 :: 1 :: 1 :: 1 :: ones r)
  have hn := square_next t (u + 2 * t) L (ones r)
  have he : ones (2 * t + 4 + r) = ones (2 * t) ++ 1 :: 1 :: 1 :: 1 :: ones r := by
    rw [show 2 * t + 4 + r = 2 * t + (4 + r) from by omega, ones_add]
    congr 1
    rw [show 4 + r = ((r + 1) + 1) + 1 + 1 from by omega]
    simp only [ones_succ]
  rw [he]
  simpa only [ones_succ, List.cons_append] using hh.trans machine hn

/-- The unbounded square-test invariant from a fresh round: after `t` nonexact passes, Q is at t, the gap is `t*(t+1)`, and the unconsumed suffix has `r+1` ones. -/
theorem square_passes (t r : ℕ) (L : Bits) :
    Runs (cfg 1 (0 :: L) (0 :: 0 :: ones (t * (t + 2) + (r + 1))))
      (cfg 1 (0 :: L) (ones t ++ 0 :: (ones (t * (t + 1)) ++ 0 :: ones (r + 1)))) := by
  induction t generalizing r with
  | zero => simpa using ReachesM.refl machine (cfg 1 (0 :: L) (0 :: 0 :: ones (r + 1)))
  | succ t ih =>
    have hh := ih (2 * t + 3 + r)
    have hn := square_pass t (t * (t + 1)) r L
    have e1 : 2 * t + 3 + r + 1 = 2 * t + 4 + r := by omega
    have e2 : t * (t + 2) + (2 * t + 3 + r + 1) = (t + 1) * (t + 1 + 2) + (r + 1) := by ring
    have e3 : t * (t + 1) + 2 * t + 2 = (t + 1) * (t + 1 + 1) := by ring
    rw [e2, e1] at hh
    rw [e3] at hn
    exact hh.trans machine hn

/-- A prefix of the travelling-hole loop, leaving `t` cells still to process. -/
theorem square_holes_prefix (a t u : ℕ) (L R : Bits) :
    Runs (cfg 1 L (ones (a + t) ++ 0 :: (ones u ++ 0 :: (ones (2 * a) ++ R))))
      (cfg 1 (ones a ++ L) (ones t ++ 0 :: (ones (u + 2 * a) ++ 0 :: R))) := by
  induction a generalizing u L with
  | zero => simpa using ReachesM.refl machine (cfg 1 L (ones t ++ 0 :: (ones u ++ 0 :: R)))
  | succ a ih =>
    have hh := square_hole (a + t) u L (ones (2 * a) ++ R)
    have hn := ih (u + 2) (1 :: L)
    have e1 : a + 1 + t = (a + t) + 1 := by omega
    have e2 : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
    have e3 : u + 2 + 2 * a = u + 2 * (a + 1) := by omega
    simpa only [e1, e2, e3, ones_succ, List.cons_append, ones_push] using hh.trans machine hn

/-- The pointer invariant really is the consecutive-square invariant. -/
theorem square_invariant (t r : ℕ) :
    t + t * (t + 1) + r + 1 = (t + 1) ^ 2 + r := by ring

end BBRank.Brocard50
