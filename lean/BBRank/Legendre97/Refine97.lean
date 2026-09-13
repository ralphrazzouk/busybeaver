import BBRank.Legendre97.Steps97
import BBRank.Legendre97.Program

/-!
# The 97-state machine halts iff Legendre's conjecture has a counterexample
-/

namespace BBRank.Legendre97.F97

open Multi Multi.Framework BBRank.Legendre BBRank.Legendre97.Program M97

abbrev pRound : List (Fin 2) := []
abbrev pCand : List (Fin 2) := [0, 1, 1, 1, 1, 1]
abbrev pDivTop : List (Fin 2) := [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1]
abbrev pModTop : List (Fin 2) := [0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1]
abbrev pHalt : List (Fin 2) := [0, 1, 1, 1, 1, 1, 1]

/-- Register equality at every location. -/
def Rep (s : Program.State) (P : List (Fin 2)) (R : R6) : Prop :=
  R.cnt = s.r.cnt ∧ R.w = s.r.w ∧ R.d = s.r.d ∧ R.r = s.r.r ∧ R.s = s.r.s ∧ R.t = s.r.t ∧
  match s.loc with
  | .roundStart => P = pRound
  | .candTop => P = pCand
  | .divTop => P = pDivTop
  | .modTop => P = pModTop
  | .halted => True

theorem simulates (s : Program.State) (P : List (Fin 2)) (R : R6) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hnh : (Program.step s).loc ≠ .halted) :
    ∃ P' R', Rep (Program.step s) P' R' ∧ RAtPos P R P' R' := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hc, hw, hd, hr, hss, ht, hrep⟩ := hrep
  simp only [] at hc hw hd hr hss ht
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart =>
    subst hrep
    refine ⟨pCand, _, ?_, step_round R⟩
    simp [Program.step, Rep, hc, hw, hd, hr, hss, ht]
  | candTop =>
    subst hrep
    by_cases hc0 : r.cnt = 0
    · exfalso; apply hnh; simp [Program.step, hc0]
    · refine ⟨pDivTop, _, ?_, step_cand_next R (by omega)⟩
      simp [Program.step, hc0, Rep, hc, hw, hd, hr, hss, ht]
  | divTop =>
    subst hrep
    by_cases hd0 : r.d = 0
    · refine ⟨pRound, R, ?_, step_div_prime R (by omega)⟩
      simp [Program.step, hd0, Rep, hc, hw, hd, hr, hss, ht]
    · refine ⟨pModTop, _, ?_, step_div_next R (by omega)⟩
      simp [Program.step, hd0, Rep, hc, hw, hd, hr, hss, ht]
  | modTop =>
    subst hrep
    by_cases hr0 : r.r = 0
    · by_cases hs0 : r.s = 0
      · refine ⟨pDivTop, R, ?_, step_mod_exact_prime R (by omega) (by omega)⟩
        simp [Program.step, hr0, hs0, Rep, hc, hw, hd, hr, hss, ht]
      · refine ⟨pCand, _, ?_, step_mod_exact_comp R (by omega) (by omega)⟩
        simp [Program.step, hr0, hs0, Rep, hc, hw, hd, hr, hss, ht]
    · by_cases hlt : r.r - 1 < r.d + r.s
      · refine ⟨pDivTop, _, ?_, step_mod_under R (by omega) (by omega)⟩
        simp [Program.step, hr0, hlt, Rep, hc, hw, hd, hr, hss, ht]
      · refine ⟨pModTop, _, ?_, step_mod_sub R (by omega) (by omega)⟩
        simp [Program.step, hr0, hlt, Rep, hc, hw, hd, hr, hss, ht]

theorem simulates_halt (s : Program.State) (P : List (Fin 2)) (R : R6) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hh : (Program.step s).loc = .halted) : RAt P R pHalt R := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hc, hw, hd, hr, hss, ht, hrep⟩ := hrep
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart => simp [Program.step] at hh
  | divTop => subst hrep; by_cases h : r.d = 0 <;> simp [Program.step, h] at hh
  | modTop =>
    subst hrep
    by_cases h : r.r = 0
    · by_cases h2 : r.s = 0 <;> simp [Program.step, h, h2] at hh
    · by_cases h2 : r.r - 1 < r.d + r.s <;> simp [Program.step, h, h2] at hh
  | candTop =>
    subst hrep
    simp only [] at hc
    have hc0 : r.cnt = 0 := by
      by_contra hne; simp [Program.step, hne] at hh
    exact N10_zero_r R (by omega)

/-! ## Start, run, halt -/

def regs0 : List ℕ := List.replicate 132 0 ++ [1] ++ List.replicate 69 0

theorem boot_list :
    lrun machine 41869 (some (⟨0, by decide⟩, List.replicate 520 0, 30))
      = some (dag0, List.replicate 10 0 ++ tape [] 51 regs0 regs0.length ++ List.replicate 53 0,
          11) := by
  native_decide

set_option maxRecDepth 4000 in
theorem boot :
    steps machine 41869 (some (init (by decide : 0 < n)))
      = some ⟨dag0, tapeAt (tape [] 51 regs0 regs0.length) 1⟩ := by
  have hinit : init (n := n) (k := k) (by decide)
      = ⟨⟨0, by decide⟩, tapeAt (List.replicate 520 (0 : Fin 2)) 30⟩ := by
    unfold init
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

def R0 : R6 := ⟨0, 0, 0, 0, 0, 0⟩

theorem regs0_eq : regs0 = R0.toList := by
  simp only [regs0, R6.toList, R0, deadPrefix]
  rfl

theorem rep_start : Rep Program.start pRound R0 := by
  simp [Rep, Program.start, R0]

/-- The machine's first instruction cycle is the program's first step: no opening. -/
theorem reaches_start :
    ∃ z, pRound.length + z ≥ 51 ∧ ReachesM machine (init (by decide : 0 < n))
      (ACfg.toCfg ⟨pRound, z, R0.toList, NREG⟩) :=
  ⟨51, by simp, ⟨41869, by rw [boot, ACfg.toCfg, regs0_eq]; rfl⟩⟩

theorem represented (i : ℕ) (hi : ∀ j ≤ i, (Program.run j).loc ≠ .halted) :
    ∃ P R z m, Rep (Program.run i) P R ∧ P.length + z ≥ 51 ∧ i ≤ m ∧
      steps machine m (some (init (by decide : 0 < n))) = some (ACfg.toCfg ⟨P, z, R.toList, NREG⟩) := by
  induction i with
  | zero =>
    obtain ⟨z, hz, m, hm⟩ := reaches_start
    exact ⟨pRound, _, z, m, rep_start, hz, by omega, hm⟩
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

def haltNode : Fin n := ⟨75, by decide⟩
theorem halt_walk : dagWalk machine dag0 pHalt.dropLast = some haltNode := by native_decide
theorem halt_path : dagPathB machine dag0 pHalt.dropLast = true := by native_decide
theorem halt_row : machine haltNode 1 = none := by native_decide

theorem halts_from_pHalt (z : ℕ) (R : R6) (hz : pHalt.length + z ≥ 51) :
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
    obtain ⟨mh, hmh⟩ := halts_from_pHalt z' R hz'
    refine ⟨mh + m' + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, steps_add, hsteps, hm', hmh]

/-- **The 97-state machine halts iff Legendre's conjecture fails.** -/
theorem halts_iff_not_legendre : Halts machine (by decide : 0 < n) ↔ ¬ LegendreConjecture := by
  rw [halts_iff_program, Program.halts_iff, legendre_iff]
  push_neg
  rfl

end BBRank.Legendre97.F97
