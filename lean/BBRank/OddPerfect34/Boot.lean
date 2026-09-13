import BBRank.OddPerfect34.Final
import BBRank.Core.Framework

/-! The actual new g11 blank boot reaches a synthetic rejected n=3,S=0 configuration. The subsequent symbolic reset, not an assumed arithmetic round for three, produces the first proper n=5 round. -/

namespace BBRank.OddPerfect34
open Turing Multi
open M34 (machine)

private def bootTape : List Bit := zeros 10 ++ ones 3 ++ zeros 11

theorem boot_list :
    Multi.Framework.lrun machine 20 (some (0, zeros 24, 12)) = some (24, bootTape, 8) := by native_decide

theorem boot_steps :
    steps machine 20 (some (Multi.init (by decide : 0 < 34))) = some (finalCfg 3 0) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 34) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 34 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 20 0 (zeros 24) 12 24 bootTape 8 boot_list]
  congr 1
  change cfg 24 (zeros 8) (0 :: 0 :: (ones 3 ++ zeros 11)) = finalCfg 3 0
  unfold finalCfg
  simp only [ones, List.replicate_zero, List.nil_append, lcfg_cons]
  blank34

theorem boot : Goes (Multi.init (by decide : 0 < 34)) (phaseCfg 0 2 5) :=
  (ReachesM.of_steps machine boot_steps).trans machine (final_empty 2)

end BBRank.OddPerfect34
