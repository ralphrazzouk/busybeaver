import BBRank.Brocard51.Cleanup
import BBRank.Core.Determinism

namespace BBRank.Brocard51
open Multi Turing
open M51 (machine)

/-- Halting from an arbitrary original-model configuration. -/
def Stops (c : Multi.Cfg 51 2) : Prop := ∃ m, steps machine m (some c) = none

theorem stops_of_runs {a b : Multi.Cfg 51 2} (hab : Runs a b) (hb : Stops b) : Stops a := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hb
  exact ⟨j + i, by rw [steps_add, hi, hj]⟩

/-- The seven small counter lengths are rejected by symbolic finite paths, with arbitrary suffix R. -/
theorem guard_small (n : ℕ) (hn : 1 ≤ n) (h8 : n < 8) (R : Bits) :
    Runs (cfg 18 (ones n ++ [0]) (0 :: R))
      (cfg 16 [0] (ones n ++ 0 :: R)) := by
  interval_cases n
  · calc
      _ ~~ cfg 19 [0] (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 [] (0 :: 1 :: 0 :: R) := by tm_left
      _ ~~ _ := by tm_right
  · calc
      _ ~~ cfg 19 [1, 0] (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 [0] (1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 21 [] (0 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ _ := by tm_right
  · calc
      _ ~~ cfg 19 [1, 1, 0] (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 [1, 0] (1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 21 [0] (1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 22 [] (0 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ _ := by tm_right
  · calc
      _ ~~ cfg 19 [1, 1, 1, 0] (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 [1, 1, 0] (1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 21 [1, 0] (1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 22 [0] (1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 23 [] (0 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ _ := by tm_right
  · calc
      _ ~~ cfg 19 [1, 1, 1, 1, 0] (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 [1, 1, 1, 0] (1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 21 [1, 1, 0] (1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 22 [1, 0] (1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 23 [0] (1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 24 [] (0 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ _ := by tm_right
  · calc
      _ ~~ cfg 19 [1, 1, 1, 1, 1, 0] (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 [1, 1, 1, 1, 0] (1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 21 [1, 1, 1, 0] (1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 22 [1, 1, 0] (1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 23 [1, 0] (1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 24 [0] (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 25 [] (0 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ _ := by tm_right
  · calc
      _ ~~ cfg 19 [1, 1, 1, 1, 1, 1, 0] (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 [1, 1, 1, 1, 1, 0] (1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 21 [1, 1, 1, 1, 0] (1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 22 [1, 1, 1, 0] (1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 23 [1, 1, 0] (1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 24 [1, 0] (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 25 [0] (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 26 [] (0 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ _ := by tm_right

/-- Eight ones trigger the unique undefined transition, for arbitrary outside tape. -/
theorem guard_eight (L R : Bits) :
    Stops (cfg 18 (ones 8 ++ L) (0 :: R)) := by
  have h : Runs (cfg 18 (ones 8 ++ L) (0 :: R)) (cfg 26 L (ones 8 ++ 0 :: R)) := by
    calc
      _ ~~ cfg 19 ([1, 1, 1, 1, 1, 1, 1] ++ L) (1 :: 0 :: R) := by tm_left
      _ ~~ cfg 20 ([1, 1, 1, 1, 1, 1] ++ L) (1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 21 ([1, 1, 1, 1, 1] ++ L) (1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 22 ([1, 1, 1, 1] ++ L) (1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 23 ([1, 1, 1] ++ L) (1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 24 ([1, 1] ++ L) (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 25 ([1] ++ L) (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
      _ ~~ cfg 26 L (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: R) := by tm_left
  apply stops_of_runs h
  refine ⟨1, ?_⟩
  rw [steps_succ, steps_zero]
  have hh : machine (26 : Fin 51) 1 = none := by row
  change (machine (26 : Fin 51) 1).map _ = none
  rw [hh]
  rfl

/-- An exact hit at a small positive n returns to multiplication, without disturbing n or F. -/
theorem exact_reject (n t u : ℕ) (hn : 1 ≤ n) (h8 : n < 8) :
    Runs (cfg 16 (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones n)) [0])
      (cfg 35 [] (ones n ++ 0 :: (ones (t + u + 1) ++ [0]))) := by
  have he : n = (n - 1) + 1 := by omega
  calc
    _ ~~ cfg 17 (ones t ++ 0 :: ones n) (0 :: (ones (u + 1) ++ [0])) :=
      left_block 16 17 0 0 0 (by row) (by row) (u + 1) _ []
    _ ~~ cfg 18 (ones n) (0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0]))) :=
      left_block 17 18 0 0 0 (by row) (by row) t _ _
    _ = cfg 18 (ones n ++ [0]) (0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0]))) := by rw [cfg_left_blank]
    _ ~~ cfg 16 [0] (ones n ++ 0 :: (ones t ++ 0 :: (ones (u + 1) ++ [0]))) := guard_small n hn h8 _
    _ ~~ cfg 31 (ones t ++ 0 :: ones n) (0 :: ones (u + 2)) := by
      simpa only [← he] using reject_return (n - 1) t u
    _ ~~ _ := prepare_multiply n t u

/-- Every exact hit with n ≥ 8 halts. -/
theorem exact_halt (n t u : ℕ) (hn : 8 ≤ n) :
    Stops (cfg 16 (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones n)) [0]) := by
  have h1 := left_block 16 17 0 0 0 (by row) (by row) (u + 1) (ones t ++ 0 :: ones n) []
  have h2 := left_block 17 18 0 0 0 (by row) (by row) t (ones n) (ones (u + 1) ++ [0])
  apply stops_of_runs (h1.trans machine h2)
  rw [show n = 8 + (n - 8) from by omega, ones_add]
  exact guard_eight _ _

end BBRank.Brocard51
