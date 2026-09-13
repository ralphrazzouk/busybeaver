import BBRank.WeakCollatz51.Next
import BBRank.Core.Framework

/-! The only bounded run used by the proof: 95 transitions from the blank tape to the first n = 3 round. All subsequent macros are symbolic. -/

namespace BBRank.WeakCollatz51

open Multi Multi.Framework State

private def bootCells : Bits := zeros 11 ++ ones 4 ++ [0] ++ ones 4 ++ [0] ++ ones 4 ++ zeros 25

private theorem boot_list :
    lrun M51.machine 95 (some (O5, zeros 50, 20)) = some (D8, bootCells, 21) := by native_decide

/-- Blank input reaches C = N = V = 1111 at D8 in exactly 95 machine transitions. -/
theorem boot : steps M51.machine 95 (some (Multi.init (by decide : 0 < 51))) = some (runCfg 4 3 3) := by
  have hi : Multi.init (n := 51) (k := 2) (by decide) = ⟨O5, tapeAt (zeros 50) 20⟩ := by
    unfold Multi.init
    exact congrArg _ (tapeAt_blank (k := 2) 50 20 (by decide)).symm
  have h := lrun_sound M51.machine 95 O5 (zeros 50) 20 D8 bootCells 21 boot_list
  have hl : (bootCells.take 21).reverse = (0 :: (ones 4 ++ 0 :: ones 4)) ++ zeros 11 := by decide
  have hr : bootCells.drop 21 = ones 4 ++ zeros 25 := by decide
  rw [hi, h]
  change some (cfg D8 (bootCells.take 21).reverse (bootCells.drop 21)) = _
  rw [hl, hr, cfg_left_blanks, cfg_blanks]
  rfl

end BBRank.WeakCollatz51
