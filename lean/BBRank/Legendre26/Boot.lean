import BBRank.Legendre26.Outer
import BBRank.Core.Framework

/-! The actual 64-step blank-tape boot, lifted from a bounds-checked finite calculation to the infinite-tape semantics. Starting in `g18` (index 0) the machine builds `1 0 1 0 111`, tests the block 3 (a prime), and the fill after that prime exit builds the seed `111 0 1111 0 1111`, i.e. the interval `n = 2` with `B = 3`, `m = 4`, `a = 4`. The head ranges over cells `-4 .. 8` relative to the start, so a 24-cell list with the start at index 12 keeps every step in bounds. -/

namespace BBRank.Legendre26
open Turing Multi
open M26 (machine)

private def bootTape : List Bit := zeros 8 ++ [1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1] ++ zeros 3

theorem boot_list :
    Multi.Framework.lrun machine 64 (some (0, zeros 24, 12)) = some (1, bootTape, 12) := by native_decide

theorem boot_steps :
    steps machine 64 (some (Multi.init (by decide : 0 < 26))) = some (candCfg 3 4 4) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 26) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 26 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 64 0 (zeros 24) 12 1 bootTape 12 boot_list]
  congr 1
  change cfg 1 (0 :: 1 :: 1 :: 1 :: zeros 8) (1 :: 1 :: 1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: zeros 3) = candCfg 3 4 4
  unfold candCfg
  blank26

theorem boot : Goes (Multi.init (by decide : 0 < 26)) (candCfg 3 4 4) := ⟨64, boot_steps⟩

end BBRank.Legendre26
