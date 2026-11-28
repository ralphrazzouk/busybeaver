import BBRank.OddMultiperfect31.Reset
import BBRank.Core.Framework

/-! The actual blank boot: the start row `g2/0` alone builds the clean entry for the represented candidate three with capacity three, one less than its span, after 35 steps. The finite run is decided by the kernel. -/

namespace BBRank.OddMultiperfect31
open Turing Multi
open M31 (machine)

private def bootTape : List Bit := zeros 8 ++ [1, 0, 1, 1, 1, 0, 1, 1, 1, 1] ++ zeros 6

theorem boot_list :
    Multi.Framework.lrun machine 35 (some (0, zeros 24, 12)) = some (0, bootTape, 15) := by decide!

theorem boot_steps :
    steps machine 35 (some (Multi.init (by decide : 0 < 31))) = some (entryCfg 3 4) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 31) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 31 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 35 0 (zeros 24) 12 0 bootTape 15 boot_list]
  congr 1
  change cfg 0 (1 :: 0 :: 1 :: 1 :: 1 :: 0 :: 1 :: zeros 8) (1 :: 1 :: 1 :: zeros 6) = entryCfg 3 4
  unfold entryCfg budget
  simp only [ones, zeros, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
  blank31

theorem entry_phase (C r : ℕ) :
    entryCfg C (2 * (r + 1)) = phaseCfg C 0 r C := by
  unfold entryCfg phaseCfg
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
  rfl

theorem round_entry (C r : ℕ) (hC : 1 ≤ C) :
    Goes (entryCfg C (2 * (r + 1)))
      (judgeCfg C (2 * (r + 1)) (wsub C C (cost (2 * r + 1) 0 r))) := by
  rw [entry_phase]
  exact round_to_final r C hC

end BBRank.OddMultiperfect31
