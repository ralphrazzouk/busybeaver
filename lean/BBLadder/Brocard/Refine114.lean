import BBLadder.Brocard.Steps114
import BBLadder.Brocard.Program

/-!
# The 114-state machine halts iff Brocard's problem has a counterexample

`Rep s P R` relates a program state to the machine at the dispatch point with pointer `P` and
registers `R`. The program's `n f k r w` are the machine's `n f k r w` directly; the scratch
registers `s s2 fl` are `0` at every program point.
-/

namespace BBLadder.Brocard.F114

open Multi Multi.Framework Program M114

def pRound : List (Fin 2) := [1, 1, 1]
def pAdvance : List (Fin 2) := [1, 1, 1, 0, 0, 1]
def pTest : List (Fin 2) := [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1]
def pHalt : List (Fin 2) := [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]

def Rep (s : Program.State) (P : List (Fin 2)) (R : R8) : Prop :=
  R.s = 0 ∧ R.s2 = 0 ∧ R.fl = 0 ∧ R.n = s.r.n ∧ R.f = s.r.f ∧ R.k = s.r.k ∧
  match s.loc with
  | .roundStart => P = pRound
  | .advance => P = pAdvance
  | .test => P = pTest ∧ R.r = s.r.r ∧ R.w = s.r.w
  | .halted => True

/-- **One program step is a machine run**, when the program does not halt at this step. -/
theorem simulates (s : Program.State) (P : List (Fin 2)) (R : R8) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hnh : (Program.step s).loc ≠ .halted) :
    ∃ P' R', Rep (Program.step s) P' R' ∧ RAtPos P R P' R' := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hs2, hfl, hn, hf, hk, hrep⟩ := hrep
  simp only [] at hn hf hk
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart =>
    simp only [] at hrep
    subst hrep
    by_cases hk0 : 0 < r.k
    · refine ⟨pAdvance, _, ?_, step_round_skip R hs0 (by omega)⟩
      simp [Program.step, if_pos hk0, Rep, pAdvance, hs0, hs2, hfl, hn, hf, hk]
    · refine ⟨pTest, _, ?_, step_round_test R hs0 (by omega)⟩
      simp [Program.step, if_neg hk0, Rep, pTest, hs0, hs2, hfl, hn, hf, hk]
  | advance =>
    simp only [] at hrep
    subst hrep
    refine ⟨pRound, _, ?_, step_advance R hs0 hs2⟩
    simp [Program.step, Rep, pRound, hs0, hs2, hfl, hn, hf, hk]
  | test =>
    obtain ⟨rfl, hr, hw⟩ := hrep
    simp only [] at hr hw
    by_cases hr0 : r.r = 0
    · exfalso; apply hnh; simp [Program.step, hr0]
    · by_cases hlt : r.r < r.w
      · refine ⟨pAdvance, _, ?_, step_test_break R hs0 (by omega) (by omega) hfl⟩
        simp [Program.step, if_neg hr0, if_pos hlt, Rep, pAdvance, hs0, hs2, hfl, hn, hf, hk]
      · refine ⟨pTest, _, ?_, step_test_sub R hs0 (by omega) (by omega) hfl⟩
        simp [Program.step, if_neg hr0, if_neg hlt, Rep, pTest, hs0, hs2, hfl, hn, hf, hk, hr, hw]

/-- **When the program halts, the machine is at the halting pointer.** -/
theorem simulates_halt (s : Program.State) (P : List (Fin 2)) (R : R8) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hh : (Program.step s).loc = .halted) : RAt P R pHalt R := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hs2, hfl, hn, hf, hk, hrep⟩ := hrep
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart => by_cases hk0 : 0 < r.k <;> simp [Program.step, hk0] at hh
  | advance => simp [Program.step] at hh
  | test =>
    obtain ⟨rfl, hr, hw⟩ := hrep
    simp only [] at hr hw
    by_cases hr0 : r.r = 0
    · exact N36_zero_r R (by omega)
    · by_cases hlt : r.r < r.w <;> simp [Program.step, hr0, hlt] at hh

/-! ## Start, run, halt -/

def regs0 : List ℕ := List.replicate 132 0 ++ [1] ++ List.replicate 69 0

theorem boot_list :
    lrun machine 41875 (some (⟨0, by decide⟩, List.replicate 520 0, 30))
      = some (dag0, List.replicate 10 0 ++ tape [] 51 regs0 regs0.length ++ List.replicate 53 0,
          11) := by
  native_decide

set_option maxRecDepth 4000 in
theorem boot :
    steps machine 41875 (some (init (by decide : 0 < n)))
      = some ⟨dag0, tapeAt (tape [] 51 regs0 regs0.length) 1⟩ := by
  have hinit : init (n := n) (k := k) (by decide)
      = ⟨⟨0, by decide⟩, tapeAt (List.replicate 520 (0 : Fin 2)) 30⟩ := by
    unfold init
    exact congrArg _ (tapeAt_blank (k := 2) 520 30 (by omega)).symm
  rw [hinit]
  have h := lrun_sound machine 41875 ⟨0, by decide⟩ (List.replicate 520 0) 30 dag0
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

def R0 : R8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem regs0_eq : regs0 = R0.toList := by
  simp only [regs0, R8.toList, R0, deadPrefix]
  rfl

/-- After the boot and the nine opening instructions (`n += 1; f += 1; k += 7`), the machine
represents `Program.start`. -/
theorem rep_start : Rep Program.start pRound ⟨1, 1, 7, 0, 0, 0, 0, 0⟩ := by
  simp [Rep, Program.start, pRound]

/-- A node lemma as an `RAt`. -/
theorem node_rat {P P' : List (Fin 2)} {R R' : R8} {zf : ℕ → ℕ}
    (h : ∀ z, P.length + z ≥ 51 → AReachesPos ⟨P, z, R.toList, NREG⟩ ⟨P', zf z, R'.toList, NREG⟩)
    (hz : ∀ z, P.length + z ≥ 51 → P'.length + zf z ≥ 51) : RAt P R P' R' :=
  fun z hz' => ⟨zf z, hz z hz', (h z hz').toAReaches⟩

/-- The nine opening cycles `N0 … N8`: `n += 1; f += 1; k += 7`. -/
theorem opening : RAt [] R0 pRound ⟨1, 1, 7, 0, 0, 0, 0, 0⟩ := by
  have h0 : RAt [] R0 [0, 1] {R0 with n := 1} :=
    node_rat (fun z hz => Nodes.N0 _ z (by gap)) (fun z hz => by gap)
  have h1 : RAt [0, 1] {R0 with n := 1} [1] {R0 with n := 1, f := 1} :=
    node_rat (fun z hz => Nodes.N1 _ z (by gap)) (fun z hz => by gap)
  have h2 : RAt [1] {R0 with n := 1, f := 1} [1, 0, 0, 0, 0, 0, 1] {R0 with n := 1, f := 1, k := 1} :=
    node_rat (fun z hz => Nodes.N2 _ z (by gap)) (fun z hz => by gap)
  have h3 : RAt [1, 0, 0, 0, 0, 0, 1] {R0 with n := 1, f := 1, k := 1} [1, 0, 0, 0, 0, 1] {R0 with n := 1, f := 1, k := 2} :=
    node_rat (fun z hz => Nodes.N3 _ z (by gap)) (fun z hz => by gap)
  have h4 : RAt [1, 0, 0, 0, 0, 1] {R0 with n := 1, f := 1, k := 2} [1, 0, 0, 0, 1] {R0 with n := 1, f := 1, k := 3} :=
    node_rat (fun z hz => Nodes.N4 _ z (by gap)) (fun z hz => by gap)
  have h5 : RAt [1, 0, 0, 0, 1] {R0 with n := 1, f := 1, k := 3} [1, 0, 0, 1] {R0 with n := 1, f := 1, k := 4} :=
    node_rat (fun z hz => Nodes.N5 _ z (by gap)) (fun z hz => by gap)
  have h6 : RAt [1, 0, 0, 1] {R0 with n := 1, f := 1, k := 4} [1, 0, 1] {R0 with n := 1, f := 1, k := 5} :=
    node_rat (fun z hz => Nodes.N6 _ z (by gap)) (fun z hz => by gap)
  have h7 : RAt [1, 0, 1] {R0 with n := 1, f := 1, k := 5} [1, 1] {R0 with n := 1, f := 1, k := 6} :=
    node_rat (fun z hz => Nodes.N7 _ z (by gap)) (fun z hz => by gap)
  have h8 : RAt [1, 1] {R0 with n := 1, f := 1, k := 6} [1, 1, 1] {R0 with n := 1, f := 1, k := 7} :=
    node_rat (fun z hz => Nodes.N8 _ z (by gap)) (fun z hz => by gap)
  exact ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8)

theorem reaches_start :
    ∃ z, pRound.length + z ≥ 51 ∧ ReachesM machine (init (by decide : 0 < n))
      (ACfg.toCfg ⟨pRound, z, (⟨1, 1, 7, 0, 0, 0, 0, 0⟩ : R8).toList, NREG⟩) := by
  have h1 : ReachesM machine (init (by decide : 0 < n)) (ACfg.toCfg ⟨[], 51, R0.toList, NREG⟩) :=
    ⟨41875, by rw [boot, ACfg.toCfg, regs0_eq]; rfl⟩
  obtain ⟨z, hz, h2⟩ := opening 51 (by simp)
  exact ⟨z, hz, h1.trans machine (areaches_sound h2)⟩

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

/-! ## The halt -/

def haltNode : Fin n := ⟨84, by decide⟩

theorem halt_walk : dagWalk machine dag0 pHalt.dropLast = some haltNode := by native_decide
theorem halt_path : dagPathB machine dag0 pHalt.dropLast = true := by native_decide
theorem halt_row : machine haltNode 1 = none := by native_decide

theorem halts_from_pHalt (z : ℕ) (R : R8) (hz : pHalt.length + z ≥ 51) :
    ∃ m, steps machine m (some (ACfg.toCfg ⟨pHalt, z, R.toList, NREG⟩)) = none := by
  have hlen : pHalt.dropLast.length = 12 := by simp [pHalt]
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
    rw [hlen, tape_ptr_cell _ _ _ _ 12 (by simp [pHalt])]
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

/-- **The 114-state machine halts iff the program halts.** -/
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

/-- **The 114-state machine halts iff Brocard's problem has a counterexample.** -/
theorem halts_iff_not_brocard : Halts machine (by decide : 0 < n) ↔ ¬ BrocardConjecture := by
  rw [halts_iff_program, Program.halts_iff, brocard_iff]
  push_neg
  rfl

end BBLadder.Brocard.F114
