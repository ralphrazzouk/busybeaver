import BBRank.Legendre29.Outer
import BBRank.Core.Framework

/-! The actual 19-step blank-tape boot, lifted from a bounds-checked finite calculation to the infinite-tape semantics. -/

namespace BBRank.Legendre29
open Turing Multi
open M29 (machine)

private def bootTape : List Bit := zeros 10 ++ [1, 1, 0, 1, 0, 1, 1] ++ zeros 7

theorem boot_list :
    Multi.Framework.lrun machine 19 (some (0, zeros 24, 12)) = some (0, bootTape, 13) := by native_decide

theorem boot_steps :
    steps machine 19 (some (Multi.init (by decide : 0 < 29))) = some (candCfg 2 1 2) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 29) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 29 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 19 0 (zeros 24) 12 0 bootTape 13 boot_list]
  congr 1
  change cfg 0 (0 :: 1 :: 1 :: zeros 10) (1 :: 0 :: 1 :: 1 :: zeros 7) = candCfg 2 1 2
  unfold candCfg
  blank29

theorem boot : Goes (Multi.init (by decide : 0 < 29)) (candCfg 2 1 2) := ⟨19, boot_steps⟩

end BBRank.Legendre29
