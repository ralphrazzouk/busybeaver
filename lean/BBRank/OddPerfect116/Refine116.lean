import BBRank.OddPerfect116.Steps116
import BBRank.OddPerfect.Program

/-!
# The 116-state machine halts iff there is an odd perfect number

The 116-state machine is the 121-state one without three resets (`sm` and `c` at the round
start, `r` before each divisor). The refinement therefore carries the facts those resets used to
establish as invariants: `sm = 0` and `c = 0` at `roundStart`, `r = 0` at `divTop`. The register
program is unchanged (`OddPerfect.Program`).
-/

namespace BBRank.OddPerfect116.F116

open Multi Multi.Framework BBRank.OddPerfect BBRank.OddPerfect.Program M116

def pRound : List (Fin 2) := [1]
def pDiv : List (Fin 2) := [1, 0, 1, 1, 1, 1]
def pFinal : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1]
def pMod : List (Fin 2) := [1, 0, 1, 1, 1, 1, 0, 1, 0, 1]
def pHalt : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1]

/-- The representation relation. Compared with the 121-state one it adds `R.sm = 0 ∧ R.c = 0` at
`roundStart` and `R.r = 0` at `divTop`: the registers the deleted resets would have cleared. -/
def Rep (s : Program.State) (P : List (Fin 2)) (R : R7) : Prop :=
  R.s = 0 ∧ R.fl = 0 ∧ R.n = s.r.n ∧
  match s.loc with
  | .roundStart => P = pRound ∧ R.sm = 0 ∧ R.c = 0 ∧ R.r = 0
  | .divTop => P = pDiv ∧ R.sm = s.r.sm ∧ R.d = s.r.d ∧ R.c = s.r.c ∧ R.r = 0
  | .modTop => P = pMod ∧ R.sm = s.r.sm ∧ R.d = s.r.d ∧ R.c = s.r.c ∧ R.r = s.r.r
  | .final => P = pFinal ∧ R.sm = s.r.sm ∧ R.c = 0 ∧ R.r = 0
  | .halted => True

theorem simulates (s : Program.State) (P : List (Fin 2)) (R : R7) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hnh : (Program.step s).loc ≠ .halted) (hn : 1 ≤ s.r.n) :
    ∃ P' R', Rep (Program.step s) P' R' ∧ RAtPos P R P' R' := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hfl, hnn, hrep⟩ := hrep
  simp only [] at hnn hn
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart =>
    obtain ⟨rfl, hsm, hc, hr⟩ := hrep
    refine ⟨pDiv, _, ?_, step_round R hs0 (by omega)⟩
    simp [Program.step, Rep, pDiv, hs0, hfl, hnn, hsm, hc, hr]
  | divTop =>
    obtain ⟨rfl, hsm, hd, hc, hr⟩ := hrep
    simp only [] at hsm hd hc
    by_cases hc0 : r.c = 0
    · refine ⟨pFinal, _, ?_, step_div_end R hs0 (by omega)⟩
      simp [Program.step, if_pos hc0, Rep, pFinal, hs0, hfl, hnn, hsm, hc, hc0, hr]
    · refine ⟨pMod, _, ?_, step_div_next R hs0 (by omega)⟩
      simp [Program.step, if_neg hc0, Rep, pMod, hs0, hfl, hnn, hsm, hd, hc, hr]
  | modTop =>
    obtain ⟨rfl, hsm, hd, hc, hr⟩ := hrep
    simp only [] at hsm hd hc hr
    by_cases hr0 : r.r = 0
    · refine ⟨pDiv, _, ?_, step_mod_zero R hs0 (by omega)⟩
      simp [Program.step, if_pos hr0, Rep, pDiv, hs0, hfl, hnn, hsm, hd, hc, hr, hr0]
    · by_cases hlt : r.r < r.d
      · refine ⟨pDiv, _, ?_, step_mod_lt R hs0 (by omega) (by omega) hfl⟩
        simp [Program.step, if_neg hr0, if_pos hlt, Rep, pDiv, hs0, hfl, hnn, hsm, hd, hc]
      · refine ⟨pMod, _, ?_, step_mod_sub R hs0 (by omega) (by omega) hfl⟩
        simp [Program.step, if_neg hr0, if_neg hlt, Rep, pMod, hs0, hfl, hnn, hsm, hd, hc, hr]
  | final =>
    obtain ⟨rfl, hsm, hc, hr⟩ := hrep
    simp only [] at hsm
    by_cases heq : r.sm = r.n
    · exfalso; apply hnh; simp [Program.step, heq]
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · refine ⟨pRound, _, ?_, step_final_lt R hs0 (by omega) hfl⟩
        simp [Program.step, if_neg heq, Rep, pRound, hs0, hfl, hnn, hc, hr]
      · refine ⟨pRound, _, ?_, step_final_gt R hs0 (by omega) hfl⟩
        simp [Program.step, if_neg heq, Rep, pRound, hs0, hfl, hnn, hc, hr]

theorem simulates_halt (s : Program.State) (P : List (Fin 2)) (R : R7) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hh : (Program.step s).loc = .halted) : RAt P R pHalt {R with sm := 0, n := R.n} := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hfl, hnn, hrep⟩ := hrep
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart => simp [Program.step] at hh
  | divTop => by_cases hc0 : r.c = 0 <;> simp [Program.step, hc0] at hh
  | modTop =>
    by_cases hr0 : r.r = 0
    · simp [Program.step, hr0] at hh
    · by_cases hlt : r.r < r.d <;> simp [Program.step, hr0, hlt] at hh
  | final =>
    obtain ⟨rfl, hsm, hc, hr⟩ := hrep
    simp only [] at hsm hnn
    by_cases heq : r.sm = r.n
    · have h1 := (N15_loop R).trans (N19_loop _)
      have h2 : RAt pFinal R [1, 0, 1, 1, 1, 1, 1, 0, 1] {R with sm := 0, n := R.n} := by
        refine h1.cast ?_
        simp [R7.mk.injEq, hs0, hfl, hsm, hnn, heq]
      exact (h2.trans (N25_zero_r _ (by simp [hfl]))).trans (N31_zero_r _ rfl)
    · simp [Program.step, heq] at hh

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

def R0 : R7 := ⟨0, 0, 0, 0, 0, 0, 0⟩

theorem regs0_eq : regs0 = R0.toList := by
  simp only [regs0, R7.toList, R0, deadPrefix]
  rfl

theorem node_rat {P P' : List (Fin 2)} {R R' : R7} {zf : ℕ → ℕ}
    (h : ∀ z, P.length + z ≥ 51 → AReachesPos ⟨P, z, R.toList, NREG⟩ ⟨P', zf z, R'.toList, NREG⟩)
    (hz : ∀ z, P.length + z ≥ 51 → P'.length + zf z ≥ 51) : RAt P R P' R' :=
  fun z hz' => ⟨zf z, hz z hz', (h z hz').toAReaches⟩

theorem opening : RAt [] R0 pRound {R0 with n := 1} :=
  node_rat (fun z hz => Nodes.N0 R0 z (by gap)) (fun z hz => by simp [pRound] at hz ⊢; omega)

theorem rep_start : Rep Program.start pRound {R0 with n := 1} := by
  simp [Rep, Program.start, pRound, R0]

theorem reaches_start :
    ∃ z, pRound.length + z ≥ 51 ∧ ReachesM machine (init (by decide : 0 < n))
      (ACfg.toCfg ⟨pRound, z, ({R0 with n := 1} : R7).toList, NREG⟩) := by
  have h1 : ReachesM machine (init (by decide : 0 < n)) (ACfg.toCfg ⟨[], 51, R0.toList, NREG⟩) :=
    ⟨41871, by rw [boot, ACfg.toCfg, regs0_eq]; rfl⟩
  obtain ⟨z, hz, h2⟩ := opening 51 (by simp)
  exact ⟨z, hz, h1.trans machine (areaches_sound h2)⟩

theorem n_pos (i : ℕ) : 1 ≤ (Program.run i).r.n := by
  induction i with
  | zero => simp [Program.run, Program.start]
  | succ i ih =>
    rw [Program.run, Function.iterate_succ_apply', ← Program.run]
    generalize hs : Program.run i = s at ih
    obtain ⟨loc, r⟩ := s
    simp only at ih
    cases loc <;> simp only [Program.step] <;> (try split_ifs) <;> (try simp only []) <;> omega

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
    obtain ⟨P', R', hrep', hrat⟩ := simulates _ P R hrep hs hnh (n_pos i)
    obtain ⟨z', hz', hpos⟩ := hrat z hz
    obtain ⟨m', hm'1, hm'⟩ := areachespos_sound hpos
    refine ⟨P', R', z', m' + m, ?_, hz', by omega, by rw [steps_add, hrun, hm']⟩
    simpa [Program.run, Function.iterate_succ_apply'] using hrep'

def haltNode : Fin n := ⟨76, by decide⟩
theorem halt_walk : dagWalk machine dag0 pHalt.dropLast = some haltNode := by native_decide
theorem halt_path : dagPathB machine dag0 pHalt.dropLast = true := by native_decide
theorem halt_row : machine haltNode 1 = none := by native_decide

theorem halts_from_pHalt (z : ℕ) (R : R7) (hz : pHalt.length + z ≥ 51) :
    ∃ m, steps machine m (some (ACfg.toCfg ⟨pHalt, z, R.toList, NREG⟩)) = none := by
  have hlen : pHalt.dropLast.length = 11 := by simp [pHalt]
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
    rw [hlen, tape_ptr_cell _ _ _ _ 11 (by simp [pHalt])]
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

/-- **The 116-state machine halts iff there is an odd perfect number.** -/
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

end BBRank.OddPerfect116.F116
