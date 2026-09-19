import BBRank.Zaremba76.Copy
import BBRank.Core.Framework

/-! Only this fixed boot uses finite execution. `Framework.lrun_sound` lifts it to the actual infinite tape. -/
namespace BBRank.Zaremba76
open Turing Multi
open M76 (machine)

private def bootTape : List Bit := zeros 8 ++ [1, 0, 1, 0, 0, 1, 1, 1, 1] ++ zeros 7

theorem boot_list :
    Multi.Framework.lrun machine 20 (some (0, zeros 24, 8)) = some (13, bootTape, 8) := by native_decide

/-- Exactly 20 steps from the blank tape to the first candidate layout `(d, b) = (2, 1)`. -/
theorem boot_steps :
    steps machine 20 (some (Multi.init (by decide : 0 < 76))) = some (candCfg 1 1) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 76) = ⟨0, tapeAt (zeros 24) 8⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 76 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 8 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 20 0 (zeros 24) 8 13 bootTape 8 boot_list]
  congr 1
  change cfg 13 (zeros 8) ([1, 0, 1, 0, 0, 1, 1, 1, 1] ++ zeros 7) = candCfg 1 1
  unfold candCfg
  blank76

theorem boot : Goes (Multi.init (by decide : 0 < 76)) (candCfg 1 1) := ⟨20, boot_steps⟩

/-- In particular, no earlier time has halted. -/
theorem boot_no_early_halt (i : ℕ) (hi : i ≤ 20) :
    Multi.nth_cfg machine (by decide : 0 < 76) i ≠ none := by
  rw [nth_cfg_eq_steps]
  intro h
  have hn := steps_mono_none machine hi _ h
  rw [boot_steps] at hn
  contradiction

/-- All 20 strict prefixes of the boot are non-`Copy` configurations; no finite candidate search is used. -/
theorem boot_prefix_list : ∀ i : Fin 20,
    (match Multi.Framework.lrun machine i.val (some (0, zeros 24, 8)) with
    | none => false
    | some (q, _, _) => q != 13) = true := by native_decide

/-- Step 20 is the first `Copy` entry, not merely a later revisit of the `(2, 1)` layout. -/
theorem boot_first_copy (i : ℕ) (hi : i < 20) (c : Multi.Cfg 76 2)
    (hc : Multi.nth_cfg machine (by decide : 0 < 76) i = some c) : c.q ≠ 13 := by
  have hb := boot_prefix_list ⟨i, hi⟩
  generalize he : Multi.Framework.lrun machine i (some (0, zeros 24, 8)) = r at hb
  cases r with
  | none => simp at hb
  | some r =>
    obtain ⟨q, l, j⟩ := r
    have hr := Multi.Framework.lrun_sound machine i 0 (zeros 24) 8 q l j he
    have hinit : Multi.init (k := 2) (by decide : 0 < 76) = ⟨0, tapeAt (zeros 24) 8⟩ := by
      unfold Multi.init
      exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 76 2))
        (Multi.Framework.tapeAt_blank (k := 2) 24 8 (by omega)).symm
    rw [nth_cfg_eq_steps, hinit, hr] at hc
    have hq := congrArg Multi.Cfg.q (Option.some.inj hc)
    have hb' : q ≠ 13 := by simpa using hb
    exact hq ▸ hb'

end BBRank.Zaremba76
