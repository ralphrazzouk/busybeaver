import BBRank.Lemoine29.Outer
import BBRank.Core.Framework

/-! The actual 34-step blank-tape boot (start `U2`, boot rows `V/0 = 1 L g7` and `g9/1 = 1 L U2`), lifted from a bounds-checked finite calculation to the infinite-tape semantics: it lands on the round for `n = 7` with `q = 2`, i.e. the tape `1^3 0 1^2` with the head on `p`'s first cell in `g0`. -/

namespace BBRank.Lemoine29
open Turing Multi
open M29 (machine)

private def bootTape : List Bit := zeros 8 ++ [1, 1, 1, 0, 1, 1] ++ zeros 10

theorem boot_list :
    Multi.Framework.lrun machine 34 (some (0, zeros 24, 12)) = some (G0, bootTape, 8) := by native_decide

theorem boot_steps :
    steps machine 34 (some (Multi.init (by decide : 0 < 29))) = some (PCfg 3 2) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 29) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 29 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 34 0 (zeros 24) 12 G0 bootTape 8 boot_list]
  congr 1
  change cfg G0 (zeros 8) (1 :: 1 :: 1 :: 0 :: 1 :: 1 :: zeros 10) = PCfg 3 2
  unfold PCfg
  blankLm

theorem boot : Goes (Multi.init (by decide : 0 < 29)) (PCfg 3 2) := ⟨34, boot_steps⟩

end BBRank.Lemoine29
