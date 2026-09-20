import BBRank.Oppermann28.Outer
import BBRank.Core.Framework

/-! The actual 57-step blank-tape boot, lifted from a bounds-checked finite calculation to the infinite-tape semantics. Started in `g18`, the machine builds the interval `k = 4` configuration `1^4 0 1^4 0 1` directly (no candidate is tested on the way) and enters `g0` on the first cell of `m = 4`. The head stays within cells 10–20 of the 24-cell list, so `lrun`'s bounds checks pass. -/

namespace BBRank.Oppermann28
open Turing Multi
open M28 (machine)

private def bootTape : List Bit := zeros 10 ++ [1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] ++ zeros 3

theorem boot_list :
    Multi.Framework.lrun machine 57 (some (G18, zeros 24, 12)) = some (G0, bootTape, 15) := by native_decide

theorem boot_steps :
    steps machine 57 (some (Multi.init (by decide : 0 < 28))) = some (candCfg 4 4 1) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 28) = ⟨G18, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 28 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 57 G18 (zeros 24) 12 G0 bootTape 15 boot_list]
  congr 1
  change cfg G0 (0 :: 1 :: 1 :: 1 :: 1 :: zeros 10) (1 :: 1 :: 1 :: 1 :: 0 :: 1 :: zeros 3) = candCfg 4 4 1
  unfold candCfg
  blankOp

theorem boot : Goes (Multi.init (by decide : 0 < 28)) (candCfg 4 4 1) := ⟨57, boot_steps⟩

end BBRank.Oppermann28
