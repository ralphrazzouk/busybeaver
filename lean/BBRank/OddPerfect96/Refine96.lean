import BBRank.OddPerfect96.Steps96
import BBRank.OddPerfect96.Program

/-!
# The 96-state machine halts iff an odd perfect number exists
-/

namespace BBRank.OddPerfect96.F96

open Multi Multi.Framework BBRank.OddPerfect BBRank.OddPerfect96.Program M96

abbrev pDivTop : List (Fin 2) := [1]
abbrev pModTop : List (Fin 2) := [1, 0, 0, 1, 0, 1]
abbrev pFin : List (Fin 2) := [1, 0, 1]
abbrev pHalt : List (Fin 2) := [1, 0, 1, 0, 0, 1, 1]

/-- Register equality at every location; at `final` the program's `d` is `0` (the divisor loop has
been exhausted), which the machine's tail needs to rebuild `d := n + 1`. -/
def Rep (s : Program.State) (P : List (Fin 2)) (R : R5) : Prop :=
  R.n = s.r.n ∧ R.sm = s.r.sm ∧ R.d = s.r.d ∧ R.r = s.r.r ∧ R.s = s.r.s ∧
  match s.loc with
  | .divTop => P = pDivTop ∧ s.r.s = 0
  | .modTop => P = pModTop
  | .final => P = pFin ∧ s.r.s = 0 ∧ s.r.d = 0
  | .halted => True

theorem simulates (s : Program.State) (P : List (Fin 2)) (R : R5) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hnh : (Program.step s).loc ≠ .halted) :
    ∃ P' R', Rep (Program.step s) P' R' ∧ RAtPos P R P' R' := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hn, hsm, hd, hr, hss, hrep⟩ := hrep
  simp only [] at hn hsm hd hr hss
  cases loc with
  | halted => exact absurd rfl hs
  | divTop =>
    obtain ⟨rfl, hs0⟩ := hrep
    simp only [] at hs0
    by_cases hd0 : r.d = 0
    · refine ⟨pFin, R, ?_, step_div_end R (by omega) (by omega)⟩
      simp [Program.step, hd0, Rep, pFin, hn, hsm, hd, hr, hss, hs0]
    · refine ⟨pModTop, _, ?_, step_div_next R (by omega) (by omega)⟩
      simp [Program.step, hd0, Rep, pModTop, hn, hsm, hd, hr, hss, hs0]
  | modTop =>
    subst hrep
    by_cases hr0 : r.r = 0
    · refine ⟨pDivTop, _, ?_, step_mod_exact R (by omega)⟩
      simp [Program.step, hr0, Rep, pDivTop, hn, hsm, hd, hr, hss]
    · by_cases hlt : r.r - 1 < r.d + r.s
      · refine ⟨pDivTop, _, ?_, step_mod_under R (by omega) (by omega)⟩
        simp [Program.step, hr0, hlt, Rep, pDivTop, hn, hsm, hd, hr, hss]
      · refine ⟨pModTop, _, ?_, step_mod_sub R (by omega) (by omega)⟩
        simp [Program.step, hr0, hlt, Rep, pModTop, hn, hsm, hd, hr, hss]
  | final =>
    obtain ⟨rfl, hs0, hd0⟩ := hrep
    simp only [] at hs0 hd0
    by_cases heq : r.sm = r.n
    · exfalso; apply hnh; simp [Program.step, heq]
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · refine ⟨pDivTop, _, ?_, step_final_lt R (by omega) (by omega) (by omega)⟩
        simp [Program.step, heq, Rep, pDivTop, hn, hsm, hd, hr, hss, hs0, hd0]
      · refine ⟨pDivTop, _, ?_, step_final_gt R (by omega) (by omega) (by omega)⟩
        simp [Program.step, heq, Rep, pDivTop, hn, hsm, hd, hr, hss, hs0, hd0]

theorem simulates_halt (s : Program.State) (P : List (Fin 2)) (R : R5) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hh : (Program.step s).loc = .halted) :
    RAt P R pHalt {R with n := 0, s := R.s + R.n, sm := R.sm - R.n} := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hn, hsm, hd, hr, hss, hrep⟩ := hrep
  cases loc with
  | halted => exact absurd rfl hs
  | divTop => simp only [] at hrep; obtain ⟨rfl, _⟩ := hrep; by_cases h : r.d = 0 <;> simp [Program.step, h] at hh
  | modTop =>
    subst hrep
    by_cases h : r.r = 0
    · simp [Program.step, h] at hh
    · by_cases h2 : r.r - 1 < r.d + r.s <;> simp [Program.step, h, h2] at hh
  | final =>
    obtain ⟨rfl, hs0, hd0⟩ := hrep
    simp only [] at hn hsm hs0 hd0
    have heq : r.sm = r.n := by
      by_contra hne; simp [Program.step, hne] at hh
    have h1 := fin_complete R (by omega)
    have h2 : RAt pFinal {R with n := 0, s := R.s + R.n, sm := R.sm - R.n} _
        {R with n := 0, s := R.s + R.n, sm := R.sm - R.n} := N3_zero_r _ rfl
    have h3 : RAt _ {R with n := 0, s := R.s + R.n, sm := R.sm - R.n} pHalt
        {R with n := 0, s := R.s + R.n, sm := R.sm - R.n} := N7_zero_r _ (by show R.sm - R.n = 0; omega)
    exact (h1.trans h2).trans h3

/-! ## Start, run, halt -/

def regs0 : List ℕ := List.replicate 132 0 ++ [1] ++ List.replicate 69 0

theorem boot_list :
    lrun machine 41871 (some (⟨0, by decide⟩, List.replicate 520 0, 30))
      = some (dag0, List.replicate 10 0 ++ tape [] 51 regs0 regs0.length ++ List.replicate 53 0,
          11) := by
  native_decide

set_option maxRecDepth 4000 in
theorem boot :
    steps machine 41871 (some (init (by decide : 0 < n)))
      = some ⟨dag0, tapeAt (tape [] 51 regs0 regs0.length) 1⟩ := by
  have hinit : init (n := n) (k := k) (by decide)
      = ⟨⟨0, by decide⟩, tapeAt (List.replicate 520 (0 : Fin 2)) 30⟩ := by
    unfold init
    exact congrArg _ (tapeAt_blank (k := 2) 520 30 (by omega)).symm
  rw [hinit]
  have h := lrun_sound machine 41871 ⟨0, by decide⟩ (List.replicate 520 0) 30 dag0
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

def R0 : R5 := ⟨0, 0, 0, 0, 0⟩

theorem regs0_eq : regs0 = R0.toList := by
  simp only [regs0, R5.toList, R0, deadPrefix]
  rfl

/-- The opening cycle `N0`: `n += 1`. -/
theorem opening : RAt [] R0 pDivTop ⟨1, 0, 0, 0, 0⟩ :=
  node_rat (R := R0) (R' := ⟨1, 0, 0, 0, 0⟩) (fun z hz => Nodes.N0 R0 z (by gap)) (fun z hz => by gap)

theorem rep_start : Rep Program.start pDivTop ⟨1, 0, 0, 0, 0⟩ := by
  simp [Rep, Program.start, pDivTop]

theorem reaches_start :
    ∃ z, pDivTop.length + z ≥ 51 ∧ ReachesM machine (init (by decide : 0 < n))
      (ACfg.toCfg ⟨pDivTop, z, (⟨1, 0, 0, 0, 0⟩ : R5).toList, NREG⟩) := by
  have h1 : ReachesM machine (init (by decide : 0 < n)) (ACfg.toCfg ⟨[], 51, R0.toList, NREG⟩) :=
    ⟨41871, by rw [boot, ACfg.toCfg, regs0_eq]; rfl⟩
  obtain ⟨z, hz, h2⟩ := opening 51 (by simp)
  exact ⟨z, hz, h1.trans machine (areaches_sound h2)⟩

theorem represented (i : ℕ) (hi : ∀ j ≤ i, (Program.run j).loc ≠ .halted) :
    ∃ P R z m, Rep (Program.run i) P R ∧ P.length + z ≥ 51 ∧ i ≤ m ∧
      steps machine m (some (init (by decide : 0 < n))) = some (ACfg.toCfg ⟨P, z, R.toList, NREG⟩) := by
  induction i with
  | zero =>
    obtain ⟨z, hz, m, hm⟩ := reaches_start
    exact ⟨pDivTop, _, z, m, rep_start, hz, by omega, hm⟩
  | succ i ih =>
    obtain ⟨P, R, z, m, hrep, hz, him, hrun⟩ := ih (fun j hj => hi j (by omega))
    have hs : (Program.run i).loc ≠ .halted := hi i (by omega)
    have hnh : (Program.step (Program.run i)).loc ≠ .halted := by
      have := hi (i + 1) (le_refl _)
      simpa [Program.run, Function.iterate_succ_apply'] using this
    obtain ⟨P', R', hrep', hrat⟩ := simulates _ P R hrep hs hnh
    obtain ⟨z', hz', hpos⟩ := hrat z hz
    obtain ⟨m', hm'1, hm'⟩ := areachespos_sound hpos
    refine ⟨P', R', z', m' + m, ?_, hz', by omega, by rw [steps_add, hrun, hm']⟩
    simpa [Program.run, Function.iterate_succ_apply'] using hrep'

def haltNode : Fin n := ⟨73, by decide⟩
theorem halt_walk : dagWalk machine dag0 pHalt.dropLast = some haltNode := by native_decide
theorem halt_path : dagPathB machine dag0 pHalt.dropLast = true := by native_decide
theorem halt_row : machine haltNode 1 = none := by native_decide

theorem halts_from_pHalt (z : ℕ) (R : R5) (hz : pHalt.length + z ≥ 51) :
    ∃ m, steps machine m (some (ACfg.toCfg ⟨pHalt, z, R.toList, NREG⟩)) = none := by
  have hlen : pHalt.dropLast.length = 6 := by simp [pHalt]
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
    rw [hlen, tape_ptr_cell _ _ _ _ 6 (by simp [pHalt])]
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

theorem halts_iff_program : Halts machine (by decide : 0 < n) ↔ Program.halts := by
  constructor
  · intro ⟨N, hN⟩
    by_contra hnot
    have hno : ∀ j, (Program.run j).loc ≠ .halted := fun j hj => hnot ⟨j, hj⟩
    obtain ⟨P, R, z, m, _, _, hNm, hm⟩ := represented N (fun j _ => hno j)
    rw [nth_cfg_eq_steps] at hN
    have := steps_mono_none machine hNm _ hN
    rw [hm] at this
    exact Option.some_ne_none _ this
  · intro ⟨j, hj⟩
    classical
    have hex : ∃ j, (Program.run j).loc = .halted := ⟨j, hj⟩
    set j₀ := Nat.find hex with hj₀
    have hj₀h : (Program.run j₀).loc = .halted := Nat.find_spec hex
    have hmin : ∀ j < j₀, (Program.run j).loc ≠ .halted := fun j h => Nat.find_min hex h
    have hj₀pos : 0 < j₀ := by
      rcases Nat.eq_zero_or_pos j₀ with h0 | h0
      · exfalso; rw [h0] at hj₀h; exact absurd hj₀h (by simp [Program.run, Program.start])
      · exact h0
    obtain ⟨i, hi⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
    rw [hi] at hj₀h hmin
    obtain ⟨P, R, z, m, hrep, hz, _, hsteps⟩ := represented i (fun j hj => hmin j (by omega))
    have hstep : (Program.step (Program.run i)).loc = .halted := by
      simpa [Program.run, Function.iterate_succ_apply'] using hj₀h
    have hrat := simulates_halt _ P R hrep (hmin i (by omega)) hstep
    obtain ⟨z', hz', hm'⟩ := hrat z hz
    obtain ⟨m', hm'⟩ := areaches_sound hm'
    obtain ⟨mh, hmh⟩ := halts_from_pHalt z' _ hz'
    refine ⟨mh + m' + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, steps_add, hsteps, hm', hmh]

/-- **The 96-state machine halts iff there is an odd perfect number.** -/
theorem halts_iff_odd_perfect : Halts machine (by decide : 0 < n) ↔ ¬ NoOddPerfect := by
  rw [halts_iff_program, Program.halts_iff, noOddPerfect_iff]
  push_neg
  rfl

/-- The same, stated with Mathlib's `Nat.Perfect`. -/
theorem halts_iff_exists_odd_natPerfect :
    Halts machine (by decide : 0 < n) ↔ ∃ m : ℕ, Odd m ∧ Nat.Perfect m := by
  rw [halts_iff_odd_perfect, noOddPerfect_iff_natPerfect]
  push_neg
  rfl

end BBRank.OddPerfect96.F96
