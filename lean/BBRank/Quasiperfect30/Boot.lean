import BBRank.Quasiperfect30.Reset
import BBRank.Core.Framework

/-! The actual blank boot: `g2` enters the boot state `X`, which joins the odd-perfect boot at FINAL one cell further out; after 45 steps the machine is at the clean entry for the represented candidate three with capacity five, one more than its span. The finite run is decided by the kernel. -/

namespace BBRank.Quasiperfect30
open Turing Multi
open M30 (machine)

private def bootTape : List Bit := zeros 8 ++ [1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1] ++ zeros 4

theorem boot_list :
    Multi.Framework.lrun machine 45 (some (0, zeros 24, 12)) = some (0, bootTape, 17) := by decide!

theorem boot_steps :
    steps machine 45 (some (Multi.init (by decide : 0 < 30))) = some (entryCfg 5 4) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 30) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 30 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 45 0 (zeros 24) 12 0 bootTape 17 boot_list]
  congr 1
  change cfg 0 (1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: 1 :: zeros 8) (1 :: 1 :: 1 :: zeros 4) = entryCfg 5 4
  unfold entryCfg budget
  simp only [ones, zeros, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
  blank30

theorem entry_phase (C r : ℕ) :
    entryCfg C (2 * (r + 1)) = phaseCfg C 0 r C := by
  unfold entryCfg phaseCfg
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
  rfl

theorem round_entry (C r : ℕ) :
    Goes (entryCfg C (2 * (r + 1)))
      (judgeCfg C (2 * (r + 1)) (C - cost (2 * r + 1) 0 r)) := by
  rw [entry_phase]
  simpa only [Nat.zero_add] using phase_loop r C 0 C le_rfl

end BBRank.Quasiperfect30
