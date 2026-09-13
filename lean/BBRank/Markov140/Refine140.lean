import BBRank.Markov140.Steps140
import BBRank.Markov.Refine156

/-!
# The 140-state machine simulates `Program2`

`Rep s P R`: the machine at the dispatch point with pointer `P` and registers `R` represents the
program state `s`. Per location (machine registers on the left):

    roundStart:  z + 1 = s.z,  d0 + 2·s.z = s.d0 + 4,  d = 0,  g = 0
    xTop:        z = s.z, d0 + s.d = s.d0, c = s.c, d = s.d, e0 + 3 = s.e0 + s.t, hr + s.h = 2, g = 0
    yTop:        as xTop but e0 + 3 = s.e0, d + g = s.d, g = s.g, e + 1 = s.e
    xNext:       as xTop but e0 + 3 = s.e0

and `s = 0` throughout. Against the 156: the machine's `d0` is emptied into `d` at the round
start and refilled by the x steps (`d0 + d` is the program's `d0` inside the round), the y-loop
consumes `g` while rebuilding `d` (`d + g` is the program's `d`), `e0` is kept at `3xz − 3`, and
the y-loop's `e` register is one less than the program's `e` (the loop's own decrement of `g` is
the first unit of every subtraction).
-/

namespace BBRank.Markov140.F140

open Multi Multi.Framework M140
open BBRank.Markov
open BBRank.Markov.F156 (MBounds mbounds_run)

def pRound : List (Fin 2) := [1]
def pXTop : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pYTop : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1]
def pXNext : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]
def pHalt : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]

def Rep (s : Program2.State) (P : List (Fin 2)) (R : R9) : Prop :=
  R.s = 0 ∧
  match s.loc with
  | .roundStart => P = pRound ∧ R.z + 1 = s.r.z ∧ R.d0 + 2 * s.r.z = s.r.d0 + 4 ∧ R.d = 0 ∧ R.g = 0
  | .xTop => P = pXTop ∧ R.z = s.r.z ∧ R.d0 + s.r.d = s.r.d0 ∧ R.c = s.r.c ∧ R.d = s.r.d ∧
      R.e0 + 3 = s.r.e0 + s.r.t ∧ R.hr + s.r.h = 2 ∧ R.g = 0
  | .yTop => P = pYTop ∧ R.z = s.r.z ∧ R.d0 + s.r.d = s.r.d0 ∧ R.c = s.r.c ∧ R.d + R.g = s.r.d ∧
      R.e0 + 3 = s.r.e0 ∧ R.hr + s.r.h = 2 ∧ R.g = s.r.g ∧ R.e + 1 = s.r.e
  | .xNext => P = pXNext ∧ R.z = s.r.z ∧ R.d0 + s.r.d = s.r.d0 ∧ R.c = s.r.c ∧ R.d = s.r.d ∧
      R.e0 + 3 = s.r.e0 ∧ R.hr + s.r.h = 2 ∧ R.g = 0
  | .halted => True

/-- Two bounds beyond `MBounds`: `e0 + t = 3xz ≥ 6` at `xTop` and `e = b − w ≥ 3` at `yTop`
(from `y < z`), both through the lockstep with `Program`. -/
theorem extra_run (i : ℕ) :
    ((Program2.run i).loc = .xTop → 4 ≤ (Program2.run i).r.e0 + (Program2.run i).r.t) ∧
    ((Program2.run i).loc = .yTop → 3 ≤ (Program2.run i).r.e) := by
  have hc := BBRank.Markov.Program.corr_run_all i
  have hinv := BBRank.Markov.Program.inv_run i
  set p := BBRank.Markov.Program.run i with hp
  set q := Program2.run i with hq
  obtain ⟨pl, pr⟩ := p
  obtain ⟨ql, qr⟩ := q
  simp only [Program2.Corr] at hc
  obtain ⟨hloc, hz, hd0, hnr, hg, hcv, he0, hew⟩ := hc
  cases pl <;> cases ql <;> simp at hloc
  · exact ⟨by simp, by simp⟩
  · -- xTop
    simp at hnr hg hcv he0 hew
    obtain ⟨hh, hd, ht⟩ := hnr
    simp only [BBRank.Markov.Program.Inv] at hinv
    obtain ⟨z, x, hx⟩ := hinv
    refine ⟨fun _ => ?_, by simp⟩
    have hz2 := hx.hz; have hx1 := hx.hx
    have hb := hx.rb; have hrz := hx.rz
    rw [he0, ht, hb, hrz]
    have : 0 ≤ (x - 1) * z := Nat.zero_le _
    nlinarith
  · -- yTop
    simp at hnr hg hcv he0 hew
    simp only [BBRank.Markov.Program.Inv] at hinv
    obtain ⟨z, x, y, hy, hxz, rd0, rh, rd, rv⟩ := hinv
    refine ⟨by simp, fun _ => ?_⟩
    have hylt : y < z := BBRank.Markov.Program.y_lt_z hy hxz
    have hb : 3 * z ≤ pr.b := by rw [hy.rb]; nlinarith [hy.hx]
    have hz2 := hy.hz
    have hw := hy.rw
    show 3 ≤ qr.e
    omega
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩

theorem simulates (s : Program2.State) (P : List (Fin 2)) (R : R9) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hnh : (Program2.step s).loc ≠ .halted) (hb : MBounds s)
    (hx : s.loc = .xTop → 4 ≤ s.r.e0 + s.r.t) (hy : s.loc = .yTop → 3 ≤ s.r.e) :
    ∃ P' R', Rep (Program2.step s) P' R' ∧ RAtPos P R P' R' := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hrep⟩ := hrep
  obtain ⟨hz2, hh2, ht, hxt, hyt, hxn⟩ := hb
  simp only [] at hz2 hh2 ht hxt hyt hxn hx hy
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart =>
    obtain ⟨rfl, hz, hd0, hd, hg⟩ := hrep
    simp only [] at hz hd0 hd hg
    refine ⟨pXTop, _, ?_, step_round R hs0 (by omega) (by omega)⟩
    simp only [Program2.step, Rep, pXTop, true_and, and_true]
    omega
  | xTop =>
    obtain ⟨rfl, hz, hd0, hc, hd, he0, hhr, hg⟩ := hrep
    simp only [] at hz hd0 hc hd he0 hhr hg
    have hx' := hx rfl
    have hh2' := hh2 (by simp)
    refine ⟨pYTop, _, ?_, step_xtop R hs0 (by omega)⟩
    simp only [Program2.step, Rep, pYTop, true_and, and_true]
    omega
  | yTop =>
    obtain ⟨rfl, hz, hd0, hc, hd, he0, hhr, hg, he⟩ := hrep
    simp only [] at hz hd0 hc hd he0 hhr hg he
    have hh2' := hh2 (by simp)
    have hy' := hy rfl
    by_cases hg0 : r.g = 0
    · by_cases hh3 : r.h + 1 = 3
      · exfalso
        apply hnh
        simp [Program2.step, hg0, hh3]
      · refine ⟨pXNext, _, ?_, step_y_hit R hs0 (by omega) (by omega)⟩
        simp only [Program2.step, if_pos hg0, if_neg hh3, Rep, pXNext, true_and, and_true]
        omega
    · by_cases hlt : r.g < r.e
      · refine ⟨pXNext, _, ?_, step_y_break R hs0 (by omega) (by omega)⟩
        simp only [Program2.step, if_neg hg0, if_pos hlt, Rep, pXNext, true_and, and_true]
        omega
      · refine ⟨pYTop, _, ?_, step_y_sub R hs0 (by omega) (by omega) (by omega)⟩
        simp only [Program2.step, if_neg hg0, if_neg hlt, Rep, pYTop, true_and, and_true]
        omega
  | xNext =>
    obtain ⟨rfl, hz, hd0, hc, hd, he0, hhr, hg⟩ := hrep
    simp only [] at hz hd0 hc hd he0 hhr hg
    have hh2' := hh2 (by simp)
    by_cases hdc : r.d < r.c
    · refine ⟨pRound, _, ?_, step_x_end R hs0 (by omega)⟩
      simp only [Program2.step, if_pos hdc, Rep, pRound, true_and, and_true]
      omega
    · have hc2 := hxn rfl (by omega)
      have ht' := ht (by simp)
      refine ⟨pXTop, _, ?_, step_x_cont R hs0 (by omega) (by omega)⟩
      simp only [Program2.step, if_neg hdc, Rep, pXTop, true_and, and_true]
      omega

theorem simulates_halt (s : Program2.State) (P : List (Fin 2)) (R : R9) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hh : (Program2.step s).loc = .halted) : RAt P R pHalt R := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hrep⟩ := hrep
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart => simp [Program2.step] at hh
  | xTop => simp [Program2.step] at hh
  | xNext =>
    by_cases hdc : r.d < r.c <;> simp [Program2.step, hdc] at hh
  | yTop =>
    obtain ⟨rfl, hz, hd0, hc, hd, he0, hhr, hg, he⟩ := hrep
    simp only [] at hz hd0 hc hd he0 hhr hg he
    by_cases hg0 : r.g = 0
    · by_cases hh3 : r.h + 1 = 3
      · have hhr0 : R.hr = 0 := by omega
        exact (N41_zero_r R (by omega)).trans (N46_zero_r R hhr0)
      · simp [Program2.step, hg0, hh3] at hh
    · by_cases hlt : r.g < r.e <;> simp [Program2.step, hg0, hlt] at hh

/-! ## Start, run, halt -/

def regs0 : List ℕ := List.replicate 132 0 ++ [1] ++ List.replicate 69 0

theorem boot_list :
    lrun machine 41869 (some (⟨0, by decide⟩, List.replicate 520 0, 30))
      = some (dag0, List.replicate 10 0 ++ tape [] 51 regs0 regs0.length ++ List.replicate 53 0,
          11) := by
  native_decide

set_option maxRecDepth 4000 in
theorem boot :
    steps machine 41869 (some (Multi.init (by decide : 0 < n)))
      = some ⟨dag0, tapeAt (tape [] 51 regs0 regs0.length) 1⟩ := by
  have hinit : Multi.init (n := n) (k := k) (by decide)
      = ⟨⟨0, by decide⟩, tapeAt (List.replicate 520 (0 : Fin 2)) 30⟩ := by
    unfold Multi.init
    exact congrArg _ (tapeAt_blank (k := 2) 520 30 (by omega)).symm
  rw [hinit]
  have h := lrun_sound machine 41869 ⟨0, by decide⟩ (List.replicate 520 0) 30 dag0
    (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length ++ List.replicate 53 0) 11 boot_list
  have htape : tapeAt (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length
        ++ List.replicate 53 0) 11
      = tapeAt (tape [] 51 regs0 regs0.length) 1 := by
    show tapeAt (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length
        ++ List.replicate 53 (default : Fin 2)) 11 = _
    rw [tapeAt_append_blanks (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length) 11 53
        (by rw [List.length_append, tape_length]; simp; omega),
      show (11 : ℕ) = 10 + 1 from rfl]
    exact tapeAt_blanks_append (tape [] 51 regs0 regs0.length) 1 10
  rw [h, htape]

def R0 : R9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem regs0_eq : regs0 = R0.toList := by
  simp only [regs0, R9.toList, R0, deadPrefix]
  rfl

theorem rep_start : Rep Program2.start pRound {R0 with z := 1} := by
  simp [Rep, Program2.start, pRound, R0]

theorem reaches_start :
    ∃ z, pRound.length + z ≥ 51 ∧ ReachesM machine (Multi.init (by decide : 0 < n))
      (ACfg.toCfg ⟨pRound, z, ({R0 with z := 1} : R9).toList, NREG⟩) := by
  have h1 : ReachesM machine (Multi.init (by decide : 0 < n)) (ACfg.toCfg ⟨[], 51, R0.toList, NREG⟩) :=
    ⟨41869, by rw [boot, ACfg.toCfg, regs0_eq]; rfl⟩
  have h2 := areaches_sound (Nodes.N0 R0 51 (by omega)).toAReaches
  exact ⟨_, by simp [pRound], h1.trans machine h2⟩

theorem represented (i : ℕ) (hi : ∀ j ≤ i, (Program2.run j).loc ≠ .halted) :
    ∃ P R z m, Rep (Program2.run i) P R ∧ P.length + z ≥ 51 ∧ i ≤ m ∧
      steps machine m (some (Multi.init (by decide : 0 < n))) = some (ACfg.toCfg ⟨P, z, R.toList, NREG⟩) := by
  induction i with
  | zero =>
    obtain ⟨z, hz, m, hm⟩ := reaches_start
    exact ⟨pRound, {R0 with z := 1}, z, m, rep_start, hz, by omega, hm⟩
  | succ i ih =>
    obtain ⟨P, R, z, m, hrep, hz, him, hrun⟩ := ih (fun j hj => hi j (by omega))
    have hs : (Program2.run i).loc ≠ .halted := hi i (by omega)
    have hnh : (Program2.step (Program2.run i)).loc ≠ .halted := by
      have := hi (i + 1) (le_refl _)
      simpa [Program2.run, Function.iterate_succ_apply'] using this
    obtain ⟨P', R', hrep', hrat⟩ := simulates _ P R hrep hs hnh (mbounds_run i) (extra_run i).1 (extra_run i).2
    obtain ⟨z', hz', hpos⟩ := hrat z hz
    obtain ⟨m', hm'1, hm'⟩ := areachespos_sound hpos
    refine ⟨P', R', z', m' + m, ?_, hz', by omega, by rw [steps_add, hrun, hm']⟩
    simpa [Program2.run, Function.iterate_succ_apply'] using hrep'

def haltNode : Fin n := ⟨101, by decide⟩
theorem halt_walk : dagWalk machine dag0 pHalt.dropLast = some haltNode := by native_decide
theorem halt_path : dagPathB machine dag0 pHalt.dropLast = true := by native_decide
theorem halt_row : machine haltNode 1 = none := by native_decide

theorem halts_from_pHalt (z : ℕ) (R : R9) (hz : pHalt.length + z ≥ 51) :
    ∃ m, steps machine m (some (ACfg.toCfg ⟨pHalt, z, R.toList, NREG⟩)) = none := by
  have hlen : pHalt.dropLast.length = 18 := by simp [pHalt]
  have hcells : ∀ j, j < pHalt.dropLast.length →
      (tape pHalt z R.toList NREG).getD (1 + j) default = pHalt.dropLast.getD j default := by
    intro j hj
    rw [tape_ptr_cell _ _ _ _ j (by simp [pHalt] at hj ⊢; omega), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_dropLast, if_pos (by rw [hlen] at hj; exact hj)]
  have h1 := dag_walk_run machine pHalt.dropLast dag0 haltNode (tape pHalt z R.toList NREG) 1
    (by rw [tape_length, hlen]; simp [pHalt]; omega) hcells (dagPath_of_B machine _ _ halt_path)
    halt_walk
  obtain ⟨m, hm⟩ := h1
  refine ⟨1 + m, ?_⟩
  rw [steps_add, show ACfg.toCfg ⟨pHalt, z, R.toList, NREG⟩
      = ⟨dag0, tapeAt (tape pHalt z R.toList NREG) 1⟩ from rfl, hm, steps_succ, steps_zero]
  have hcell : (tape pHalt z R.toList NREG).getD (1 + pHalt.dropLast.length) default = 1 := by
    rw [hlen, tape_ptr_cell _ _ _ _ 18 (by simp [pHalt])]
    rfl
  have hhead : (tapeAt (tape pHalt z R.toList NREG) (1 + pHalt.dropLast.length)).head = 1 := by
    rw [head_tapeAt, hcell]
  have hstep : Multi.step machine ⟨haltNode, tapeAt (tape pHalt z R.toList NREG)
      (1 + pHalt.dropLast.length)⟩ = none := by
    show (machine haltNode (tapeAt (tape pHalt z R.toList NREG) (1 + pHalt.dropLast.length)).1).map _
      = none
    rw [show (tapeAt (tape pHalt z R.toList NREG) (1 + pHalt.dropLast.length)).1
        = (tapeAt (tape pHalt z R.toList NREG) (1 + pHalt.dropLast.length)).head from rfl, hhead,
      halt_row]
    rfl
  rw [Option.some_bind, hstep]

theorem halts_iff_program2 : Halts machine (by decide : 0 < n) ↔ Program2.halts := by
  constructor
  · intro ⟨N, hN⟩
    by_contra hnot
    have hno : ∀ j, (Program2.run j).loc ≠ .halted := fun j hj => hnot ⟨j, hj⟩
    obtain ⟨P, R, z, m, _, _, hNm, hm⟩ := represented N (fun j _ => hno j)
    rw [nth_cfg_eq_steps] at hN
    have := steps_mono_none machine hNm _ hN
    rw [hm] at this
    exact Option.some_ne_none _ this
  · intro ⟨j, hj⟩
    classical
    have hex : ∃ j, (Program2.run j).loc = .halted := ⟨j, hj⟩
    set j₀ := Nat.find hex with hj₀
    have hj₀h : (Program2.run j₀).loc = .halted := Nat.find_spec hex
    have hmin : ∀ j < j₀, (Program2.run j).loc ≠ .halted := fun j h => Nat.find_min hex h
    have hj₀pos : 0 < j₀ := by
      rcases Nat.eq_zero_or_pos j₀ with h0 | h0
      · exfalso; rw [h0] at hj₀h; exact absurd hj₀h (by simp [Program2.run, Program2.start])
      · exact h0
    obtain ⟨i, hi⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
    rw [hi] at hj₀h hmin
    obtain ⟨P, R, z, m, hrep, hz, _, hsteps⟩ := represented i (fun j hj => hmin j (by omega))
    have hstep : (Program2.step (Program2.run i)).loc = .halted := by
      simpa [Program2.run, Function.iterate_succ_apply'] using hj₀h
    have hrat := simulates_halt _ P R hrep (hmin i (by omega)) hstep
    obtain ⟨z', hz', hm'⟩ := hrat z hz
    obtain ⟨m', hm'⟩ := areaches_sound hm'
    obtain ⟨mh, hmh⟩ := halts_from_pHalt z' R hz'
    refine ⟨mh + m' + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, steps_add, hsteps, hm', hmh]

/-- **The 140-state machine halts iff the Markov uniqueness conjecture fails.** -/
theorem halts_iff_not_uniqueness : Halts machine (by decide : 0 < n) ↔ ¬ MarkovUniqueness := by
  rw [halts_iff_program2, BBRank.Markov.Program.program2_halts_iff, BBRank.Markov.Program.halts_iff', markovUniqueness_iff]
  push_neg
  rfl

end BBRank.Markov140.F140
