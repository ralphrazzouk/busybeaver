import BBRank.Brocard51.Basic

namespace BBRank.Brocard51

open Multi Turing
open M51 (machine)

/-- The actual blank-tape boot reaches n = 1, F = 1. Even this finite fact is proved by symbolic steps, without `native_decide`. -/
theorem boot :
    Runs (Multi.init (by decide : 0 < 51)) (cfg 1 [0, 1] [0, 0, 1]) := by
  calc
    _ = cfg 0 [0] [0, 0, 0, 0] := by
      change cfg 0 [] [] = cfg 0 ([] ++ [0]) ((([] ++ [0]) ++ [0]) ++ [0] ++ [0])
      simp only [cfg_left_blank, cfg_right_blank]
    _ ~~ cfg 44 [1, 0] [0, 0, 0] := by tm_right
    _ ~~ cfg 45 [1, 1, 0] [0, 0] := by tm_right
    _ ~~ cfg 46 [1, 1, 1, 0] [0] := by tm_right
    _ ~~ cfg 47 [1, 1, 0] [1, 1] := by tm_left
    _ ~~ cfg 47 [1, 0] [1, 1, 1] := by tm_left
    _ ~~ cfg 47 [0] [1, 1, 1, 1] := by tm_left
    _ ~~ cfg 47 [] [0, 1, 1, 1, 1] := by tm_left
    _ ~~ cfg 0 [1] [1, 1, 1, 1] := by tm_right
    _ ~~ cfg 48 [0, 1] [1, 1, 1] := by tm_right
    _ ~~ cfg 49 [0, 0, 1] [1, 1] := by tm_right
    _ ~~ _ := by tm_left

end BBRank.Brocard51
