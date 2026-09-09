import BBLadder.Markov.Steps156
import BBLadder.Markov.Invariant

/-!
# The 156-state machine simulates `Program2`

`Rep s P R` says the machine at the dispatch point with pointer `P` and registers `R` represents
the program state `s`. The correspondence, per location (machine registers on the left):

    roundStart:  z + 1 = s.z,  d0 + 2·s.z − 4 = s.d0,  d = 0,  g = 0,  f = 0,  s = 0
    xTop:        z = s.z, d0 = s.d0, c = s.c, d = s.d, e0 + 2 = s.e0 + s.t, hr + s.h = 2, g = f = s = 0
    yTop:        z = s.z, d0 = s.d0, c = s.c, d = s.d, e0 + 2 = s.e0, hr + s.h = 2, g = s.g, e = s.e, f = s = 0
    xNext:       as yTop with g = 0

The machine keeps `e0 = 3xz − 2` where `Program2` keeps `3xz`; the register `t = 3z` has no
machine counterpart (it is three increments per unit of `z`); the hit budget `hr` counts down
where `h` counts up.
-/

namespace BBLadder.Markov.F156

open Multi Multi.Framework Program2 M156

/-- Pointers of the program points. -/
def pRound : List (Fin 2) := [1]
def pXTop : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pYTop : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1]
def pXNext : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]
/-- The pointer at which the program halts: the y-loop test with `g = 0` and no hit budget left
takes `1.decnz hr`'s failing branch to `1011111111111101110111`. -/
def pHalt : List (Fin 2) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]

/-- The representation relation. -/
def Rep (s : Program2.State) (P : List (Fin 2)) (R : R10) : Prop :=
  R.s = 0 ∧ R.f = 0 ∧
  match s.loc with
  | .roundStart => P = pRound ∧ R.z + 1 = s.r.z ∧ R.d0 + 2 * s.r.z = s.r.d0 + 4 ∧ R.d = 0 ∧ R.g = 0
  | .xTop => P = pXTop ∧ R.z = s.r.z ∧ R.d0 = s.r.d0 ∧ R.c = s.r.c ∧ R.d = s.r.d ∧
      R.e0 + 2 = s.r.e0 + s.r.t ∧ R.hr + s.r.h = 2 ∧ R.g = 0
  | .yTop => P = pYTop ∧ R.z = s.r.z ∧ R.d0 = s.r.d0 ∧ R.c = s.r.c ∧ R.d = s.r.d ∧
      R.e0 + 2 = s.r.e0 ∧ R.hr + s.r.h = 2 ∧ R.g = s.r.g ∧ R.e = s.r.e
  | .xNext => P = pXNext ∧ R.z = s.r.z ∧ R.d0 = s.r.d0 ∧ R.c = s.r.c ∧ R.d = s.r.d ∧
      R.e0 + 2 = s.r.e0 ∧ R.hr + s.r.h = 2 ∧ R.g = 0
  | .halted => True

/-- What the machine needs of a `Program2` state, over and above the correspondence: `z ≥ 2`
everywhere; in the y-loop, `e ≥ 2` when it subtracts and `h ≤ 2`; at `xNext`, `c ≥ 2` when the
x-loop continues and `e0 ≥ 3`. These are the `Bounds` of `Program2.lean` read through `Corr`. -/
def MBounds (s : Program2.State) : Prop :=
  2 ≤ s.r.z ∧ (s.loc = .yTop ∨ s.loc = .xNext ∨ s.loc = .xTop → s.r.h ≤ 2) ∧
  (s.loc ≠ .roundStart → s.r.t = 3 * s.r.z) ∧
  (s.loc = .xTop → 3 ≤ s.r.e0 + s.r.t) ∧
  (s.loc = .yTop → s.r.g ≠ 0 → s.r.e ≤ s.r.g → 2 ≤ s.r.e) ∧
  (s.loc = .xNext → s.r.c ≤ s.r.d → 2 ≤ s.r.c)

/-- **One `Program2` step is a machine run** (of at least one step) between representing
configurations, whenever the program does not halt at this step. -/
theorem simulates (s : Program2.State) (P : List (Fin 2)) (R : R10) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hnh : (Program2.step s).loc ≠ .halted) (hb : MBounds s) :
    ∃ P' R', Rep (Program2.step s) P' R' ∧ RAtPos P R P' R' := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hf0, hrep⟩ := hrep
  obtain ⟨hz2, hh2, ht, hxt, hyt, hxn⟩ := hb
  simp only [] at hz2 hh2 ht hxt hyt hxn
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
    have hxt' := hxt rfl
    have hh2' := hh2 (by simp)
    refine ⟨pYTop, _, ?_, step_xtop R hs0 (by omega)⟩
    simp only [Program2.step, Rep, pYTop, true_and, and_true]
    omega
  | yTop =>
    obtain ⟨rfl, hz, hd0, hc, hd, he0, hhr, hg, he⟩ := hrep
    simp only [] at hz hd0 hc hd he0 hhr hg he
    have hh2' := hh2 (by simp)
    by_cases hg0 : r.g = 0
    · by_cases hh3 : r.h + 1 = 3
      · exfalso
        apply hnh
        simp [Program2.step, hg0, hh3]
      · refine ⟨pXNext, _, ?_, step_y_hit R hs0 (by omega) (by omega)⟩
        simp only [Program2.step, if_pos hg0, if_neg hh3, Rep, pXNext, true_and, and_true]
        omega
    · by_cases hlt : r.g < r.e
      · refine ⟨pXNext, _, ?_, step_y_break R hs0 (by omega) (by omega) hf0⟩
        simp only [Program2.step, if_neg hg0, if_pos hlt, Rep, pXNext, true_and, and_true]
        omega
      · have he2 := hyt rfl hg0 (by omega)
        refine ⟨pYTop, _, ?_, step_y_sub R hs0 (by omega) (by omega) (by omega) hf0⟩
        simp only [Program2.step, if_neg hg0, if_neg hlt, Rep, pYTop, true_and, and_true]
        omega
  | xNext =>
    obtain ⟨rfl, hz, hd0, hc, hd, he0, hhr, hg⟩ := hrep
    simp only [] at hz hd0 hc hd he0 hhr hg
    have hh2' := hh2 (by simp)
    by_cases hdc : r.d < r.c
    · refine ⟨pRound, _, ?_, step_x_end R hs0 (by omega) hf0⟩
      simp only [Program2.step, if_pos hdc, Rep, pRound, true_and, and_true]
      omega
    · have hc2 := hxn rfl (by omega)
      have ht' := ht (by simp)
      refine ⟨pXTop, _, ?_, step_x_cont R hs0 (by omega) (by omega) hf0⟩
      simp only [Program2.step, if_neg hdc, Rep, pXTop, true_and, and_true]
      omega

/-- **When `Program2` halts, the machine is at the halting pointer.** The halting step is the
y-loop test with `g = 0` and `h = 2`: the machine takes `1.decnz hr`'s zero branch to `pHalt`. -/
theorem simulates_halt (s : Program2.State) (P : List (Fin 2)) (R : R10) (hrep : Rep s P R)
    (hs : s.loc ≠ .halted) (hh : (Program2.step s).loc = .halted) (hb : MBounds s) :
    RAt P R pHalt R := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hs0, hf0, hrep⟩ := hrep
  obtain ⟨hz2, hh2, ht, hxt, hyt, hxn⟩ := hb
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart => simp [Program2.step] at hh
  | xTop => simp [Program2.step] at hh
  | xNext =>
    by_cases hdc : r.d < r.c <;> simp [Program2.step, hdc] at hh
  | yTop =>
    obtain ⟨rfl, hz, hd0, hc, hd, he0, hhr, hg, he⟩ := hrep
    simp only [] at hz hd0 hc hd he0 hhr hg he
    have hh2' := hh2 (by simp)
    by_cases hg0 : r.g = 0
    · by_cases hh3 : r.h + 1 = 3
      · -- hr = 0: `1.decnz hr` fails
        have hhr0 : R.hr = 0 := by omega
        exact (N61_zero_r R (by omega)).trans (N65_zero_r R hhr0)
      · simp [Program2.step, hg0, hh3] at hh
    · by_cases hlt : r.g < r.e <;> simp [Program2.step, hg0, hlt] at hh

/-- `MBounds` holds along the run of `Program2`, via the lockstep with `Program` and its invariant. -/
theorem mbounds_run (i : ℕ) : MBounds (Program2.run i) := by
  have hc := Program.corr_run_all i
  have hinv := Program.inv_run i
  have hb := Program.bounds_of_inv _ hinv
  set p := Program.run i with hp
  set q := Program2.run i with hq
  obtain ⟨pl, pr⟩ := p
  obtain ⟨ql, qr⟩ := q
  simp only [Program2.Corr] at hc
  obtain ⟨hloc, hz, hd0, hnr, hg, hcv, he0, hew⟩ := hc
  simp only [Program2.Bounds] at hb
  obtain ⟨hz2, hv, hb3, hw, hw2, hv2⟩ := hb
  simp only [MBounds]
  cases pl <;> cases ql <;> simp at hloc
  · -- roundStart
    simp at hnr hg hcv he0 hew hv hb3 hw hw2 hv2
    exact ⟨by omega, by simp, by simp, by simp, by simp, by simp⟩
  · -- xTop
    simp at hnr hg hcv he0 hew hv hb3 hw hw2 hv2
    obtain ⟨hh, hd, ht⟩ := hnr
    simp only [Program.Inv] at hinv
    obtain ⟨z, x, hx⟩ := hinv
    refine ⟨by omega, fun _ => by rw [hh]; exact hx.rh, fun _ => by rw [ht, hz], fun _ => ?_,
      by simp, by simp⟩
    omega
  · -- yTop
    simp at hnr hg hcv he0 hew hv hb3 hw hw2 hv2
    obtain ⟨hh, hd, ht⟩ := hnr
    simp only [Program.Inv] at hinv
    obtain ⟨z, x, y, hy, hxz, rd0, rh, rd, rv⟩ := hinv
    refine ⟨by omega, fun _ => by rw [hh]; exact rh, fun _ => by rw [ht, hz], by simp,
      fun _ hg0 hge => ?_, by simp⟩
    -- e ≥ 2 when e ≤ g: from `Bounds` w + 2 ≤ b with e + w = b
    have := hw2 (by rw [← hg]; exact hg0) (by omega)
    omega
  · -- xNext
    simp at hnr hg hcv he0 hew hv hb3 hw hw2 hv2
    obtain ⟨hh, hd, ht⟩ := hnr
    simp only [Program.Inv] at hinv
    obtain ⟨z, x, hx⟩ := hinv
    refine ⟨by omega, fun _ => by rw [hh]; exact hx.rh, fun _ => by rw [ht, hz], by simp, by simp,
      fun _ hcd => ?_⟩
    -- c ≥ 2 when c ≤ d: from `Bounds` v + 2 ≤ 3z with c + v = 3z
    have := hv2 (by omega)
    omega
  · -- halted
    simp at hnr hg hcv he0 hew
    exact ⟨by omega, by simp, fun _ => by rw [hnr.2.2, hz], by simp, by simp, by simp⟩

/-! ## Start, run, halt -/

/-- The all-zero registers. -/
def R0 : R10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The boot's register file is the all-zero record's file. -/
theorem regs0_eq : regs0 = R0.toList := by
  simp only [regs0, R10.toList, R0, deadPrefix]
  rfl

/-- After the boot and the program's first instruction (`z += 1`), the machine represents
`Program2.start`. -/
theorem rep_start : Rep Program2.start pRound {R0 with z := 1} := by
  simp [Rep, Program2.start, pRound, R0]

/-- The machine run from the blank tape to the representation of `Program2.start`. -/
theorem reaches_start :
    ReachesM machine (init (by decide : 0 < n))
      (ACfg.toCfg ⟨pRound, 51 - 1 - 1 + 1, ({R0 with z := 1} : R10).toList, NREG⟩) := by
  have h1 : ReachesM machine (init (by decide : 0 < n)) (ACfg.toCfg ⟨[], 51, R0.toList, NREG⟩) :=
    ⟨41871, by rw [boot, ACfg.toCfg, regs0_eq]; rfl⟩
  have h2 := areaches_sound (Nodes.N0 R0 51 (by omega)).toAReaches
  exact h1.trans machine h2

/-- Every representing configuration is a real configuration: `RAt` gives a machine run. -/
theorem rat_reaches {P R P' R'} (h : RAt P R P' R') (z : ℕ) (hz : P.length + z ≥ 51) :
    ∃ z', P'.length + z' ≥ 51 ∧
      ReachesM machine (ACfg.toCfg ⟨P, z, R.toList, NREG⟩) (ACfg.toCfg ⟨P', z', R'.toList, NREG⟩) := by
  obtain ⟨z', hz', hr⟩ := h z hz
  exact ⟨z', hz', areaches_sound hr⟩

/-- **After `i` program steps there is a representing machine configuration**, reached from the
blank tape, as long as the program has not halted. -/
theorem represented (i : ℕ) (hi : ∀ j ≤ i, (Program2.run j).loc ≠ .halted) :
    ∃ P R z m, Rep (Program2.run i) P R ∧ P.length + z ≥ 51 ∧ i ≤ m ∧
      steps machine m (some (init (by decide : 0 < n))) = some (ACfg.toCfg ⟨P, z, R.toList, NREG⟩) := by
  induction i with
  | zero =>
    obtain ⟨m, hm⟩ := reaches_start
    exact ⟨pRound, {R0 with z := 1}, 51 - 1 - 1 + 1, m, rep_start, by simp [pRound], by omega, hm⟩
  | succ i ih =>
    obtain ⟨P, R, z, m, hrep, hz, him, hrun⟩ := ih (fun j hj => hi j (by omega))
    have hs : (Program2.run i).loc ≠ .halted := hi i (by omega)
    have hnh : (Program2.step (Program2.run i)).loc ≠ .halted := by
      have := hi (i + 1) (le_refl _)
      simpa [Program2.run, Function.iterate_succ_apply'] using this
    obtain ⟨P', R', hrep', hrat⟩ := simulates _ P R hrep hs hnh (mbounds_run i)
    obtain ⟨z', hz', hpos⟩ := hrat z hz
    obtain ⟨m', hm'1, hm'⟩ := areachespos_sound hpos
    refine ⟨P', R', z', m' + m, ?_, hz', by omega, by rw [steps_add, hrun, hm']⟩
    simpa [Program2.run, Function.iterate_succ_apply'] using hrep'

/-! ## The halt -/

/-- `main().1.12.3.2`, the node whose cdr is the machine's single undefined transition. -/
def haltNode : Fin n := ⟨88, by decide⟩


theorem halt_walk : dagWalk machine dag0 pHalt.dropLast = some haltNode := by native_decide
theorem halt_path : dagPathB machine dag0 pHalt.dropLast = true := by native_decide
theorem halt_row : machine haltNode 1 = none := by native_decide

/-- **The halting configuration.** From the dispatch point with pointer `pHalt` the machine walks
the pointer to `haltNode`, reads the last `1`, and has no transition: `steps` becomes `none`. -/
theorem halts_from_pHalt (z : ℕ) (R : R10) (hz : pHalt.length + z ≥ 51) :
    ∃ m, steps machine m (some (ACfg.toCfg ⟨pHalt, z, R.toList, NREG⟩)) = none := by
  have hlen : pHalt.dropLast.length = 21 := by simp [pHalt]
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
  -- the cell under the head is the pointer's last `1`
  have hcell : (tape pHalt z R.toList NREG).getD (1 + pHalt.dropLast.length) default = 1 := by
    rw [hlen, tape_ptr_cell _ _ _ _ 21 (by simp [pHalt])]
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

/-- **The 156-state machine halts iff `Program2` halts.** -/
theorem halts_iff_program2 : Halts machine (by decide : 0 < n) ↔ Program2.halts := by
  constructor
  · -- machine halts ⇒ program halts: otherwise representing configurations exist at arbitrarily
    -- late machine steps, but `none` is absorbing
    intro ⟨N, hN⟩
    by_contra hnot
    have hno : ∀ j, (Program2.run j).loc ≠ .halted := fun j hj => hnot ⟨j, hj⟩
    obtain ⟨P, R, z, m, _, _, hNm, hm⟩ := represented N (fun j _ => hno j)
    rw [nth_cfg_eq_steps] at hN
    have := steps_mono_none machine hNm _ hN
    rw [hm] at this
    exact Option.some_ne_none _ this
  · -- program halts ⇒ machine halts: follow the run to the halting step
    intro ⟨j, hj⟩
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
    have hrat := simulates_halt _ P R hrep (hmin i (by omega)) hstep (mbounds_run i)
    obtain ⟨z', hz', hm'⟩ := rat_reaches hrat z hz
    obtain ⟨m', hm'⟩ := hm'
    obtain ⟨mh, hmh⟩ := halts_from_pHalt z' R hz'
    refine ⟨mh + m' + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, steps_add, hsteps, hm', hmh]

/-- **The 156-state machine halts iff the Markov uniqueness conjecture fails.** -/
theorem halts_iff_not_uniqueness : Halts machine (by decide : 0 < n) ↔ ¬ MarkovUniqueness := by
  rw [halts_iff_program2, Program.program2_halts_iff, Program.halts_iff', markovUniqueness_iff]
  push_neg
  rfl

end BBLadder.Markov.F156
