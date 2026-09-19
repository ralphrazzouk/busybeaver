import BBRank.Oppermann29.Outer
import BBRank.Core.Framework

/-! The actual 51-step blank-tape boot, lifted from a bounds-checked finite calculation to the infinite-tape semantics. The boot passes through the pre-interval `(2, 4)`, where it finds the prime `2` at `m = 2`, and lands on the interval `k = 4` configuration `1^4 0 1^4 0 1`. -/

namespace BBRank.Oppermann29
open Turing Multi
open M29 (machine)

private def bootTape : List Bit := zeros 8 ++ [1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] ++ zeros 5

theorem boot_list :
    Multi.Framework.lrun machine 51 (some (0, zeros 24, 12)) = some (G0, bootTape, 13) := by native_decide

theorem boot_steps :
    steps machine 51 (some (Multi.init (by decide : 0 < 29))) = some (candCfg 4 4 1) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 29) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 29 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 51 0 (zeros 24) 12 G0 bootTape 13 boot_list]
  congr 1
  change cfg G0 (0 :: 1 :: 1 :: 1 :: 1 :: zeros 8) (1 :: 1 :: 1 :: 1 :: 0 :: 1 :: zeros 5) = candCfg 4 4 1
  unfold candCfg
  blankOp

theorem boot : Goes (Multi.init (by decide : 0 < 29)) (candCfg 4 4 1) := ⟨51, boot_steps⟩

end BBRank.Oppermann29
