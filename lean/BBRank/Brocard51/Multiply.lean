import BBRank.Brocard51.Basic

/-! Nested travelling-hole copying in states OA–OK. All copy counts and source lengths are universally quantified; the machine is the actual merged table. -/

namespace BBRank.Brocard51

open Multi Turing
open M51 (machine)

/-- Copy one source cell to the end of the right block and restore its travelling hole. -/
theorem copy_hole (t v : ℕ) (L : Bits) :
    Runs (cfg 37 L (ones (t + 1) ++ 0 :: ones v))
      (cfg 37 (1 :: L) (ones t ++ 0 :: ones (v + 1))) := by
  calc
    _ = cfg 37 L (1 :: (ones t ++ 0 :: (ones v ++ [0]))) := by
      simp only [ones_succ, ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 38 (0 :: L) (ones t ++ 0 :: (ones v ++ [0])) := by tm_right
    _ ~~ cfg 38 (ones t ++ 0 :: L) (0 :: (ones v ++ [0])) := scanR 38 (by row) t _ _
    _ ~~ cfg 39 (0 :: (ones t ++ 0 :: L)) (ones v ++ [0]) := by tm_right
    _ ~~ cfg 39 (ones v ++ 0 :: (ones t ++ 0 :: L)) [0] := scanR 39 (by row) v _ _
    _ ~~ cfg 40 (ones t ++ 0 :: L) (0 :: (ones v ++ [1])) :=
      left_block 39 40 0 1 0 (by row) (by row) v _ []
    _ = cfg 40 (ones t ++ 0 :: L) (0 :: ones (v + 1)) := by rw [ones_snoc]
    _ ~~ cfg 41 L (0 :: (ones t ++ 0 :: ones (v + 1))) :=
      left_block 40 41 0 0 0 (by row) (by row) t _ _
    _ ~~ _ := by tm_right

/-- Copy an unbounded source block once. `L` is arbitrary and every source cell is restored. -/
theorem copy_source (f v : ℕ) (L : Bits) :
    Runs (cfg 37 L (ones f ++ 0 :: ones v))
      (cfg 37 (ones f ++ L) (0 :: ones (v + f))) := by
  induction f generalizing v L with
  | zero => simpa using ReachesM.refl machine (cfg 37 L (0 :: ones v))
  | succ f ih =>
    have h := (copy_hole f v L).trans machine (ih (v + 1) (1 :: L))
    simpa only [ones_push, ones_succ, List.cons_append, show v + 1 + f = v + (f + 1) from by omega] using h

/-- One outer n-hole triggers one whole copy of F, then is restored. -/
theorem multiply_hole (t f v : ℕ) (L : Bits) :
    Runs (cfg 35 L (ones (t + 1) ++ 0 :: (ones f ++ 0 :: ones v)))
      (cfg 35 (1 :: L) (ones t ++ 0 :: (ones f ++ 0 :: ones (v + f)))) := by
  calc
    _ = cfg 35 L (1 :: (ones t ++ 0 :: (ones f ++ 0 :: ones v))) := by rw [ones_succ]; rfl
    _ ~~ cfg 36 (0 :: L) (ones t ++ 0 :: (ones f ++ 0 :: ones v)) := by tm_right
    _ ~~ cfg 36 (ones t ++ 0 :: L) (0 :: (ones f ++ 0 :: ones v)) := scanR 36 (by row) t _ _
    _ ~~ cfg 37 (0 :: (ones t ++ 0 :: L)) (ones f ++ 0 :: ones v) := by tm_right
    _ ~~ cfg 37 (ones f ++ 0 :: (ones t ++ 0 :: L)) (0 :: ones (v + f)) := copy_source f v _
    _ ~~ cfg 42 (ones t ++ 0 :: L) (0 :: (ones f ++ 0 :: ones (v + f))) :=
      left_block 37 42 0 0 0 (by row) (by row) f _ _
    _ ~~ cfg 43 L (0 :: (ones t ++ 0 :: (ones f ++ 0 :: ones (v + f)))) :=
      left_block 42 43 0 0 0 (by row) (by row) t _ _
    _ ~~ _ := by tm_right

/-- The actual nested multiplication loop appends `n*f` ones, preserving n and F. -/
theorem multiply_copies (n f v : ℕ) (L : Bits) :
    Runs (cfg 35 L (ones n ++ 0 :: (ones f ++ 0 :: ones v)))
      (cfg 35 (ones n ++ L) (0 :: (ones f ++ 0 :: ones (v + n * f)))) := by
  induction n generalizing v L with
  | zero => simpa using ReachesM.refl machine (cfg 35 L (0 :: (ones f ++ 0 :: ones v)))
  | succ n ih =>
    have h := (multiply_hole n f v L).trans machine (ih (v + f) (1 :: L))
    simpa only [ones_push, ones_succ, List.cons_append,
      show v + f + n * f = v + (n + 1) * f from by ring] using h

/-- Finalization consumes the original separator and creates the new separator and two pointer zeros. In particular, the BOOT/FD and FB2/NE merges are used only on their proved symbols. -/
theorem finalize (f v : ℕ) (L : Bits) :
    Runs (cfg 35 L (0 :: (ones f ++ 0 :: ones v)))
      (cfg 1 (0 :: 1 :: L) (0 :: 0 :: ones (f + v))) := by
  calc
    _ = cfg 35 L (0 :: (ones f ++ 0 :: (ones v ++ [0, 0]))) := by
      simp only [show ([0, 0] : Bits) = [0] ++ [0] from rfl,
        ← List.cons_append, ← List.append_assoc, cfg_right_blank]
    _ ~~ cfg 44 (0 :: L) (ones f ++ 0 :: (ones v ++ [0, 0])) := by tm_right
    _ ~~ cfg 44 (ones f ++ 0 :: L) (0 :: (ones v ++ [0, 0])) := scanR 44 (by row) f _ _
    _ ~~ cfg 45 (1 :: (ones f ++ 0 :: L)) (ones v ++ [0, 0]) := by tm_right
    _ ~~ cfg 45 (ones v ++ 1 :: (ones f ++ 0 :: L)) [0, 0] := scanR 45 (by row) v _ _
    _ ~~ cfg 46 (1 :: (ones v ++ 1 :: (ones f ++ 0 :: L))) [0] := by tm_right
    _ = cfg 46 (ones (f + v + 2) ++ 0 :: L) [0] := by
      rw [ones_push, ← List.append_assoc, ← ones_add]
      rw [show f + v + 2 = (v + 1 + f) + 1 from by omega, ones_succ]
      rfl
    _ ~~ cfg 47 L (0 :: (ones (f + v + 2) ++ [1])) :=
      left_block 46 47 0 1 0 (by row) (by row) (f + v + 2) L []
    _ = cfg 47 L (0 :: 1 :: 1 :: 1 :: ones (f + v)) := by
      rw [ones_snoc]
      simp only [show f + v + 2 + 1 = ((f + v + 1) + 1) + 1 from rfl, ones_succ]
    _ ~~ cfg 0 (1 :: L) (1 :: 1 :: 1 :: ones (f + v)) := by tm_right
    _ ~~ cfg 48 (0 :: 1 :: L) (1 :: 1 :: ones (f + v)) := by tm_right
    _ ~~ cfg 49 (0 :: 0 :: 1 :: L) (1 :: ones (f + v)) := by tm_right
    _ ~~ _ := by tm_left

/-- Full factorial multiplication and pointer reset from the *correct* OA entry layout. -/
theorem multiply (n f : ℕ) (L : Bits) :
    Runs (cfg 35 L (ones n ++ 0 :: (ones f ++ [0])))
      (cfg 1 (0 :: (ones (n + 1) ++ L)) (0 :: 0 :: ones ((n + 1) * f))) := by
  have h := (multiply_copies n f 0 L).trans machine (finalize f (0 + n * f) (ones n ++ L))
  simpa only [ones_zero, Nat.zero_add, ones_succ, List.cons_append,
    show f + n * f = (n + 1) * f from by ring] using h

end BBRank.Brocard51
