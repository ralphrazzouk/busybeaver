import BBRank.WeakCollatz43.Next
import BBRank.Core.Framework

/-! Exact finite boot of the actual table, including the preliminary round 2 and its ignored equality guard. -/

namespace BBRank.WeakCollatz43

open Multi Multi.Framework State

private def bootCells : Bits := zeros 15 ++ [1] ++ zeros 4 ++ ones 4 ++ [0] ++ ones 4 ++ zeros 31

private theorem boot_list :
    lrun M43.machine 213 (some (OB, zeros 60, 20)) = some (O5, bootCells, 25) := by native_decide

/-- Blank OB reaches fresh n = v = k = 3, c = 2, occupied suffix zero, in 213 transitions. -/
theorem boot : steps M43.machine 213 (some (Multi.init (by decide : 0 < 43))) = some (runCfg 2 0 3 3) := by
  have hi : Multi.init (n := 43) (k := 2) (by decide) = ⟨OB, tapeAt (zeros 60) 20⟩ := by
    unfold Multi.init
    exact congrArg _ (tapeAt_blank (k := 2) 60 20 (by decide)).symm
  have h := lrun_sound M43.machine 213 OB (zeros 60) 20 O5 bootCells 25 boot_list
  have hl : (bootCells.take 25).reverse = (0 :: (ones 4 ++ 0 :: cap 2 0)) ++ zeros 15 := by decide
  have hr : bootCells.drop 25 = ones 4 ++ zeros 31 := by decide
  rw [hi, h]
  change some (cfg O5 (bootCells.take 25).reverse (bootCells.drop 25)) = _
  rw [hl, hr, cfg_left_blanks, cfg_blanks]
  rfl

end BBRank.WeakCollatz43
