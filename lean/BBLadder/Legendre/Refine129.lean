import BBLadder.Legendre.Steps129
import BBLadder.Legendre.Program

/-!
# The 129-state machine halts iff Legendre's conjecture has a counterexample
-/

namespace BBLadder.Legendre.F129

open Multi Multi.Framework Program M129

def pRound : List (Fin 2) := [1]
def pCand : List (Fin 2) := [1, 0, 1, 1, 1, 1]
def pVerdict : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1]
def pDiv : List (Fin 2) := [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1]
def pMod : List (Fin 2) := [1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1]
def pHalt : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 0, 0, 1]

/-- Program `n` is the round about to run; the machine's `n` is one less until the round's
`n.inc` — but the machine increments `n` at the *end* of the round (`verdict_go`), while the
program increments at `roundStart`. So at `roundStart` machine `n` = program `n`; from `candTop`
on, machine `n` = program `n − 1`. `cnt` at `candTop`: machine `cnt` = program `cnt`. -/
def Rep (s : Program.State) (P : List (Fin 2)) (R : R9) : Prop :=
  R.s = 0 ∧ R.fl = 0 ∧ R.p = s.r.p ∧
  match s.loc with
  | .roundStart => P = pRound ∧ R.n = s.r.n ∧ R.fnd = 0
  | .candTop => P = pCand ∧ R.n + 1 = s.r.n ∧ R.cnt = s.r.cnt ∧ R.fnd = s.r.fnd
  | .verdict => P = pVerdict ∧ R.n + 1 = s.r.n ∧ R.fnd = s.r.fnd
  | .divTop => P = pDiv ∧ R.n + 1 = s.r.n ∧ R.cnt = s.r.cnt ∧ R.fnd = s.r.fnd ∧ R.d = s.r.d ∧ R.c = s.r.c
  | .modTop => P = pMod ∧ R.n + 1 = s.r.n ∧ R.cnt = s.r.cnt ∧ R.fnd = s.r.fnd ∧ R.d = s.r.d ∧
      R.c = s.r.c ∧ R.r = s.r.r
  | .halted => True

theorem simulates (s : Program.State) (P : List (Fin 2)) (R : R9) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hnh : (Program.step s).loc ≠ .halted) (hp : 1 ≤ s.r.p) :
    ∃ P' R', Rep (Program.step s) P' R' ∧ RAtPos P R P' R' := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hfl, hpp, hrep⟩ := hrep
  simp only [] at hpp hp
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart =>
    obtain ⟨rfl, hn, hfnd⟩ := hrep
    simp only [] at hn hfnd
    refine ⟨pCand, _, ?_, step_round R hs0⟩
    simp [Program.step, Rep, pCand, hs0, hfl, hpp, hn, hfnd]
    omega
  | candTop =>
    obtain ⟨rfl, hn, hcnt, hfnd⟩ := hrep
    simp only [] at hn hcnt hfnd
    by_cases hc0 : r.cnt = 0
    · refine ⟨pVerdict, _, ?_, step_cand_end R hs0 (by omega)⟩
      simp [Program.step, if_pos hc0, Rep, pVerdict, hs0, hfl, hpp, hn, hfnd]
    · refine ⟨pDiv, _, ?_, step_cand_next R hs0 (by omega) (by omega)⟩
      simp [Program.step, if_neg hc0, Rep, pDiv, hs0, hfl, hpp, hn, hcnt, hfnd]
  | verdict =>
    obtain ⟨rfl, hn, hfnd⟩ := hrep
    simp only [] at hn hfnd
    by_cases hf0 : r.fnd = 0
    · exfalso; apply hnh; simp [Program.step, hf0]
    · refine ⟨pRound, _, ?_, step_verdict_go R hs0 (by omega)⟩
      simp [Program.step, if_neg hf0, Rep, pRound, hs0, hfl, hpp, hn]
  | divTop =>
    obtain ⟨rfl, hn, hcnt, hfnd, hd, hc⟩ := hrep
    simp only [] at hn hcnt hfnd hd hc
    by_cases hc0 : r.c = 0
    · refine ⟨pCand, _, ?_, step_div_prime R hs0 (by omega)⟩
      simp [Program.step, if_pos hc0, Rep, pCand, hs0, hfl, hpp, hn, hcnt, hfnd]
    · refine ⟨pMod, _, ?_, step_div_next R hs0 (by omega)⟩
      simp [Program.step, if_neg hc0, Rep, pMod, hs0, hfl, hpp, hn, hcnt, hfnd, hd, hc]
  | modTop =>
    obtain ⟨rfl, hn, hcnt, hfnd, hd, hc, hr⟩ := hrep
    simp only [] at hn hcnt hfnd hd hc hr
    by_cases hr0 : r.r = 0
    · refine ⟨pCand, _, ?_, step_mod_zero R hs0 (by omega)⟩
      simp [Program.step, if_pos hr0, Rep, pCand, hs0, hfl, hpp, hn, hcnt, hfnd]
    · by_cases hlt : r.r < r.d
      · refine ⟨pDiv, _, ?_, step_mod_lt R hs0 (by omega) (by omega) hfl⟩
        simp [Program.step, if_neg hr0, if_pos hlt, Rep, pDiv, hs0, hfl, hpp, hn, hcnt, hfnd, hd, hc]
      · refine ⟨pMod, _, ?_, step_mod_sub R hs0 (by omega) (by omega) hfl⟩
        simp [Program.step, if_neg hr0, if_neg hlt, Rep, pMod, hs0, hfl, hpp, hn, hcnt, hfnd, hd, hc, hr]

theorem simulates_halt (s : Program.State) (P : List (Fin 2)) (R : R9) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hh : (Program.step s).loc = .halted) : RAt P R pHalt R := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hfl, hpp, hrep⟩ := hrep
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart => simp [Program.step] at hh
  | candTop => by_cases hc0 : r.cnt = 0 <;> simp [Program.step, hc0] at hh
  | divTop => by_cases hc0 : r.c = 0 <;> simp [Program.step, hc0] at hh
  | modTop =>
    by_cases hr0 : r.r = 0
    · simp [Program.step, hr0] at hh
    · by_cases hlt : r.r < r.d <;> simp [Program.step, hr0, hlt] at hh
  | verdict =>
    obtain ⟨rfl, hn, hfnd⟩ := hrep
    simp only [] at hfnd
    by_cases hf0 : r.fnd = 0
    · exact N15_zero_r R (by omega)
    · simp [Program.step, hf0] at hh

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

def R0 : R9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem regs0_eq : regs0 = R0.toList := by
  simp only [regs0, R9.toList, R0, deadPrefix]
  rfl

theorem node_rat {P P' : List (Fin 2)} {R R' : R9} {zf : ℕ → ℕ}
    (h : ∀ z, P.length + z ≥ 51 → AReachesPos ⟨P, z, R.toList, NREG⟩ ⟨P', zf z, R'.toList, NREG⟩)
    (hz : ∀ z, P.length + z ≥ 51 → P'.length + zf z ≥ 51) : RAt P R P' R' :=
  fun z hz' => ⟨zf z, hz z hz', (h z hz').toAReaches⟩

/-- The opening `p += 1`. -/
theorem opening : RAt [] R0 pRound {R0 with p := 1} :=
  node_rat (fun z hz => Nodes.N0 R0 z (by gap)) (fun z hz => by simp [pRound] at hz ⊢; omega)

theorem rep_start : Rep Program.start pRound {R0 with p := 1} := by
  simp [Rep, Program.start, pRound, R0]

theorem reaches_start :
    ∃ z, pRound.length + z ≥ 51 ∧ ReachesM machine (init (by decide : 0 < n))
      (ACfg.toCfg ⟨pRound, z, ({R0 with p := 1} : R9).toList, NREG⟩) := by
  have h1 : ReachesM machine (init (by decide : 0 < n)) (ACfg.toCfg ⟨[], 51, R0.toList, NREG⟩) :=
    ⟨41871, by rw [boot, ACfg.toCfg, regs0_eq]; rfl⟩
  obtain ⟨z, hz, h2⟩ := opening 51 (by simp)
  exact ⟨z, hz, h1.trans machine (areaches_sound h2)⟩

/-- `p ≥ 1` throughout the program. -/
theorem p_pos (i : ℕ) : 1 ≤ (Program.run i).r.p := by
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
    obtain ⟨P', R', hrep', hrat⟩ := simulates _ P R hrep hs hnh (p_pos i)
    obtain ⟨z', hz', hpos⟩ := hrat z hz
    obtain ⟨m', hm'1, hm'⟩ := areachespos_sound hpos
    refine ⟨P', R', z', m' + m, ?_, hz', by omega, by rw [steps_add, hrun, hm']⟩
    simpa [Program.run, Function.iterate_succ_apply'] using hrep'

def haltNode : Fin n := ⟨79, by decide⟩
theorem halt_walk : dagWalk machine dag0 pHalt.dropLast = some haltNode := by native_decide
theorem halt_path : dagPathB machine dag0 pHalt.dropLast = true := by native_decide
theorem halt_row : machine haltNode 1 = none := by native_decide

theorem halts_from_pHalt (z : ℕ) (R : R9) (hz : pHalt.length + z ≥ 51) :
    ∃ m, steps machine m (some (ACfg.toCfg ⟨pHalt, z, R.toList, NREG⟩)) = none := by
  have hlen : pHalt.dropLast.length = 9 := by simp [pHalt]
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
    rw [hlen, tape_ptr_cell _ _ _ _ 9 (by simp [pHalt])]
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

/-- **The 129-state machine halts iff Legendre's conjecture fails.** -/
theorem halts_iff_not_legendre : Halts machine (by decide : 0 < n) ↔ ¬ LegendreConjecture := by
  rw [halts_iff_program, Program.halts_iff, legendre_iff]
  push_neg
  rfl

end BBLadder.Legendre.F129
