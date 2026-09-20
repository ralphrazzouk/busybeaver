import BBRank.Giuga82.Copy
import BBRank.Core.Framework

/-! Only this fixed boot uses finite execution. Framework.lrun_sound lifts it to the actual infinite tape.

The 82's boot row `g0/0 = 1 R REJ_ERASE` writes a 1 and falls into the rejection cleanup; after 8 steps the run is the 83's blank run at its step 3 (state `COPY_LEFT`, translated one cell left), and both machines then coincide, so the clean `n = 2, d = 2` division entry is reached at step 29 (the 83's 24 plus 5). -/
namespace BBRank.Giuga82
open Turing Multi
open M82 (machine)

private def bootTape : List Bit := zeros 7 ++ [1, 1, 0, 0, 1] ++ zeros 12

theorem boot_list :
    Multi.Framework.lrun machine 29 (some (0, zeros 24, 8)) = some (10, bootTape, 7) := by native_decide

theorem boot_steps :
    steps machine 29 (some (Multi.init (by decide : 0 < 82))) = some (divCfg 2 2) := by
  have hi : Multi.init (k := 2) (by decide : 0 < 82) = ⟨0, tapeAt (zeros 24) 8⟩ := by
    unfold Multi.init
    exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 82 2))
      (Multi.Framework.tapeAt_blank (k := 2) 24 8 (by omega)).symm
  rw [hi, Multi.Framework.lrun_sound machine 29 0 (zeros 24) 8 10 bootTape 7 boot_list]
  congr 1
  change cfg 10 (zeros 7) ([1, 1, 0, 0, 1] ++ zeros 12) = divCfg 2 2
  unfold divCfg
  blank82

theorem boot : Goes (Multi.init (by decide : 0 < 82)) (divCfg 2 2) := ⟨29, boot_steps⟩

/-- In particular, no earlier time has halted. -/
theorem boot_no_early_halt (i : ℕ) (hi : i ≤ 29) :
    Multi.nth_cfg machine (by decide : 0 < 82) i ≠ none := by
  rw [nth_cfg_eq_steps]
  intro h
  have hn := steps_mono_none machine hi _ h
  rw [boot_steps] at hn
  contradiction

/-- All 29 strict prefixes of the boot are non-DIV configurations; no finite candidate search is used. -/
theorem boot_prefix_list : ∀ i : Fin 29,
    (match Multi.Framework.lrun machine i.val (some (0, zeros 24, 8)) with
    | none => false
    | some (q, _, _) => q != 10) = true := by native_decide

/-- Step 29 is the first DIV entry, not merely a later revisit of the clean n=2 configuration. -/
theorem boot_first_div (i : ℕ) (hi : i < 29) (c : Multi.Cfg 82 2)
    (hc : Multi.nth_cfg machine (by decide : 0 < 82) i = some c) : c.q ≠ 10 := by
  have hb := boot_prefix_list ⟨i, hi⟩
  generalize he : Multi.Framework.lrun machine i (some (0, zeros 24, 8)) = r at hb
  cases r with
  | none => simp at hb
  | some r =>
    obtain ⟨q, l, j⟩ := r
    have hr := Multi.Framework.lrun_sound machine i 0 (zeros 24) 8 q l j he
    have hinit : Multi.init (k := 2) (by decide : 0 < 82) = ⟨0, tapeAt (zeros 24) 8⟩ := by
      unfold Multi.init
      exact congrArg (fun t => (⟨0, t⟩ : Multi.Cfg 82 2))
        (Multi.Framework.tapeAt_blank (k := 2) 24 8 (by omega)).symm
    rw [nth_cfg_eq_steps, hinit, hr] at hc
    have hq := congrArg Multi.Cfg.q (Option.some.inj hc)
    have hb' : q ≠ 10 := by simpa using hb
    exact hq ▸ hb'

end BBRank.Giuga82
