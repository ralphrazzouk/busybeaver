import BBRank.OddPerfect30.Reset
import BBRank.Core.Framework

/-! The actual blank boot: 19 steps to the rejected capacity-two shape, then the proved 21-step reset to proper represented candidate three. -/

namespace BBRank.OddPerfect30
open Turing Multi
open M30 (machine)

private def bootTape : List Bit := zeros 10 ++ [1, 0, 1, 1, 0, 1, 1] ++ zeros 7

theorem boot_list :
    Multi.Framework.lrun machine 19 (some (0, zeros 24, 12)) = some (22, bootTape, 13) := by native_decide

theorem boot_rejected :
    steps machine 19 (some (Multi.init (by decide : 0 < 30))) = some (finalCfg 2 2) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 30) = ⟨0, tapeAt (zeros 24) 12⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 30 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 12 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 19 0 (zeros 24) 12 22 bootTape 13 boot_list]
  congr 1
  change cfg 22 (1 :: 0 :: 1 :: zeros 10) (1 :: 0 :: 1 :: 1 :: zeros 7) = finalCfg 2 2
  unfold finalCfg judgeCfg budget
  simp only [ones, zeros, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, lcfg_cons]
  blank30

/-- The exact proper entry at step 40 is derived using the symbolic reset, not a second sampled boot fact. -/
theorem boot_steps :
    steps machine 40 (some (Multi.init (by decide : 0 < 30))) = some (entryCfg 4) := by
  have h := reset_run 2 2 (by omega) (by decide)
  unfold Runs at h
  rw [show 40 = 21 + 19 by rfl, steps_add, boot_rejected, h]

theorem entry_phase (r : ℕ) :
    entryCfg (2 * (r + 1)) = phaseCfg (2 * (r + 1)) 0 r (2 * (r + 1)) := by
  unfold entryCfg phaseCfg
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
  rfl

theorem round_entry (r : ℕ) :
    Goes (entryCfg (2 * (r + 1)))
      (finalCfg (2 * (r + 1)) (2 * (r + 1) - cost (2 * r + 1) 0 r)) := by
  rw [entry_phase]
  exact round_to_final r _ le_rfl

end BBRank.OddPerfect30
