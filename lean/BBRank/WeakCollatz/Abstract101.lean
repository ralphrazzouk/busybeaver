import BBRank.WeakCollatz.Framework101

/-!
# The 101-state machine at the register level

Between `main().0` visits the machine performs exactly one of six things (`cycle_*` in
`Framework101.lean`). Forgetting the tape and keeping only what those theorems track — the
instruction pointer, the register values, the selection — gives a small abstract machine, `AStep`,
and `astep_sound` says every abstract step is a real run of the machine between the two
`main().0` configurations.

`AStep` is the interface between the tape proofs and the arithmetic: above it, everything is
about lists of naturals; below it, everything is about cells. The hypotheses of each constructor
are the decidable side conditions of the corresponding cycle theorem — the DAG walk along the
pointer, its transparency, the exit row, the pointer's blank-run bound — so an abstract step is
built from a table row and nothing else.
-/

namespace BBRank.WeakCollatz.F101

open Multi Multi.Framework Turing M101

/-- Register-level configuration at `main().0`: pointer, gap, registers, selection. -/
structure ACfg where
  ip : List (Fin 2)
  z : ℕ
  regs : List ℕ
  sel : ℕ

/-- The machine configuration an `ACfg` stands for. -/
def ACfg.toCfg (a : ACfg) : Cfg n 2 := ⟨dag0, tapeAt (tape a.ip a.z a.regs a.sel) 1⟩

/-- One instruction cycle, at the register level. -/
inductive AStep : ACfg → ACfg → Prop
  | sel (X : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u a : ℕ) (post : List ℕ) (q : Fin n)
      (hz : 3 ≤ z) (hpath : dagPathB machine dag0 X = true) (hwalk : dagWalk machine dag0 X = some q)
      (hq : machine q 0 = some (F101.sel, ⟨Dir.right, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨X, z, blk ++ u :: a :: post, blk.length + 1⟩
            ⟨X ++ [1], z - 1, blk ++ u :: a :: post, blk.length⟩
  | selFirst (X : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u : ℕ) (hblk : blk ≠ []) (q : Fin n)
      (hz : 3 ≤ z) (hpath : dagPathB machine dag0 X = true) (hwalk : dagWalk machine dag0 X = some q)
      (hq : machine q 0 = some (F101.sel, ⟨Dir.right, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨X, z, blk ++ [u], (blk ++ [u]).length⟩ ⟨X ++ [1], z - 1, blk ++ [u], blk.length⟩
  | inc (X : List (Fin 2)) (m z : ℕ) (pre : List ℕ) (a : ℕ) (post : List ℕ)
      (hpre : pre ≠ []) (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0 (descend X ++ List.replicate m 1) = true)
      (hwalk : dagWalk machine dag0 (descend X ++ List.replicate m 1) = some F101.inc)
      (hsafe : IPSafeD DEPTH X) :
      AStep ⟨descend X ++ List.replicate m 1, z, pre ++ a :: post, pre.length⟩
            ⟨X ++ [1], z + m, pre ++ (a + 1) :: post, (pre ++ (a + 1) :: post).length⟩
  | decPos (X : List (Fin 2)) (m z : ℕ) (pre : List ℕ) (a : ℕ) (post : List ℕ)
      (hpre : pre ≠ []) (ha : 1 ≤ a) (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0 (descend X ++ List.replicate m 1) = true)
      (hwalk : dagWalk machine dag0 (descend X ++ List.replicate m 1) = some F101.dec)
      (hsafe : IPSafeD DEPTH X) :
      AStep ⟨descend X ++ List.replicate m 1, z, pre ++ a :: post, pre.length⟩
            ⟨X ++ [1], z + 1 + m, pre ++ (a - 1) :: post, (pre ++ (a - 1) :: post).length⟩
  | decZero (X : List (Fin 2)) (m1 m2 z : ℕ) (blk : List ℕ) (u : ℕ) (post : List ℕ)
      (hpost : post ≠ []) (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0
        (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = true)
      (hwalk : dagWalk machine dag0
        (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = some F101.dec)
      (hsafe : IPSafeD DEPTH X) :
      AStep ⟨descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1, z,
              (blk ++ [u]) ++ 0 :: post, (blk ++ [u]).length⟩
            ⟨X ++ [1], z + 1 + m2 + 1 + m1, (blk ++ [u]) ++ 0 :: post,
              ((blk ++ [u]) ++ 0 :: post).length⟩
  | decZeroLast (X : List (Fin 2)) (m1 m2 z : ℕ) (blk : List ℕ) (u : ℕ) (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0
        (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = true)
      (hwalk : dagWalk machine dag0
        (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = some F101.dec)
      (hsafe : IPSafeD DEPTH X) :
      AStep ⟨descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1, z,
              (blk ++ [u]) ++ [0], (blk ++ [u]).length⟩
            ⟨X ++ [1], z + 1 + m2 + 1 + m1, (blk ++ [u]) ++ [0], ((blk ++ [u]) ++ [0]).length⟩
  | cont1 (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (q : Fin n)
      (hz : 2 ≤ z) (hX : 0 < X.length)
      (hpath : dagPathB machine dag0 (X ++ [1]) = true)
      (hwalk : dagWalk machine dag0 (X ++ [1]) = some q)
      (hq : machine q 1 = some (F101.cont1, ⟨Dir.left, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨X ++ [1, 1], z, regs, sel⟩ ⟨X, z + 2, regs, sel⟩
  | cont2 (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (q : Fin n)
      (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0 (X ++ [1, 0, 1]) = true)
      (hwalk : dagWalk machine dag0 (X ++ [1, 0, 1]) = some q)
      (hq : machine q 1 = some (F101.cont2, ⟨Dir.left, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨X ++ [1, 0, 1, 1], z, regs, sel⟩ ⟨X, z + 4, regs, sel⟩
  | cont0 (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (q : Fin n)
      (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0 X = true) (hwalk : dagWalk machine dag0 X = some q)
      (hq : machine q 1 = some (F101.cont0, ⟨Dir.left, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨X ++ [1], z, regs, sel⟩ ⟨X, z + 1, regs, sel⟩
  | brk1 (X : List (Fin 2)) (m1 m2 z : ℕ) (regs : List ℕ) (sel : ℕ) (q : Fin n) (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0 (levels X [m1, m2]) = true)
      (hwalk : dagWalk machine dag0 (levels X [m1, m2]) = some q)
      (hq : machine q 1 = some (F101.brk1, ⟨Dir.left, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨levels X [m1, m2] ++ [1], z, regs, sel⟩ ⟨X ++ [1], z + 1 + m2 + 1 + m1, regs, sel⟩
  | brk4 (X : List (Fin 2)) (ms : List ℕ) (hms : ms.length = 4) (z : ℕ) (regs : List ℕ) (sel : ℕ)
      (q : Fin n) (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0 (levels X ms) = true)
      (hwalk : dagWalk machine dag0 (levels X ms) = some q)
      (hq : machine q 1 = some (F101.brk3, ⟨Dir.left, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨levels X ms ++ [1], z, regs, sel⟩ ⟨X ++ [1], z + 1 + ms.length + ms.sum - 1, regs, sel⟩
  | brkK (j : ℕ) (hj : j ≤ 3) (X : List (Fin 2)) (ms : List ℕ) (hms : ms.length = j + 1) (z : ℕ)
      (regs : List ℕ) (sel : ℕ) (q : Fin n) (hz : 2 ≤ z)
      (hpath : dagPathB machine dag0 (levels X ms) = true)
      (hwalk : dagWalk machine dag0 (levels X ms) = some q)
      (hq : machine q 1 = some (F101.brkSt j, ⟨Dir.left, 0⟩)) (hsafe : IPSafeD DEPTH X) :
      AStep ⟨levels X ms ++ [1], z, regs, sel⟩ ⟨X ++ [1], z + 1 + ms.length + ms.sum - 1, regs, sel⟩

/-- **Every abstract step is a run of the machine.** -/
theorem astep_sound {a b : ACfg} (h : AStep a b) : ReachesM machine a.toCfg b.toCfg := by
  cases h with
  | sel X z blk u a post q hz hpath hwalk hq hsafe =>
    exact cycle_sel X z blk u a post q (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath) hwalk hq
      (hsafe_cycle_d DEPTH X (z - 1) _ _ (DEPTH + 2) hsafe)
  | selFirst X z blk u hblk q hz hpath hwalk hq hsafe =>
    exact cycle_sel_first X z blk u hblk q (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath) hwalk
      hq hsafe
  | inc X m z pre a post hpre hz hpath hwalk hsafe =>
    exact cycle_inc X m z pre hpre a post (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath) hwalk
      (hsafe_cycle_d DEPTH X _ _ _ (DEPTH + 2) hsafe)
  | decPos X m z pre a post hpre ha hz hpath hwalk hsafe =>
    exact cycle_decnz_pos X m z pre hpre a ha post (DEPTH + 2) (le_refl _) hz
      (dagPath_of_B machine _ _ hpath) hwalk (hsafe_cycle_d DEPTH X _ _ _ (DEPTH + 2) hsafe)
  | decZero X m1 m2 z blk u post hpost hz hpath hwalk hsafe =>
    exact cycle_decnz_zero X m1 m2 z blk u post hpost (DEPTH + 2) (le_refl _) hz
      (dagPath_of_B machine _ _ hpath) hwalk (hsafe_cycle_d DEPTH X _ _ _ (DEPTH + 2) hsafe)
  | decZeroLast X m1 m2 z blk u hz hpath hwalk hsafe =>
    exact cycle_decnz_zero_last X m1 m2 z blk u (DEPTH + 2) (le_refl _) hz
      (dagPath_of_B machine _ _ hpath) hwalk (hsafe_cycle_d DEPTH X _ _ _ (DEPTH + 2) hsafe)
  | cont1 X z regs sel q hz hX hpath hwalk hq hsafe =>
    exact cycle_continue X z regs sel q (DEPTH + 2) (le_refl _) hz hX (dagPath_of_B machine _ _ hpath) hwalk
      hq hsafe
  | cont2 X z regs sel q hz hpath hwalk hq hsafe =>
    exact cycle_continue2 X z regs sel q (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath) hwalk
      hq hsafe
  | cont0 X z regs sel q hz hpath hwalk hq hsafe =>
    exact cycle_continue0 X z regs sel q (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath) hwalk
      hq hsafe
  | brk1 X m1 m2 z regs sel q hz hpath hwalk hq hsafe =>
    exact cycle_break1 X m1 m2 z regs sel q (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath) hwalk
      hq hsafe
  | brk4 X ms hms z regs sel q hz hpath hwalk hq hsafe =>
    exact cycle_break3 X ms hms z regs sel q (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath) hwalk
      hq hsafe
  | brkK j hj X ms hms z regs sel q hz hpath hwalk hq hsafe =>
    exact cycle_breakK j hj X ms hms z regs sel q (DEPTH + 2) (le_refl _) hz (dagPath_of_B machine _ _ hpath)
      hwalk hq hsafe

/-- **Trailing car-descents are gap.** `⟨X ++ 0^k, z − k, …⟩` and `⟨X, z, …⟩` are the same tape,
so the abstract machine may pass between them freely. This is how a `SEL` row's walked pointer
`[1,0,0,0]` and the written pointer `[1]` at `main().0` are reconciled. -/
theorem toCfg_descend (X : List (Fin 2)) (k z : ℕ) (regs : List ℕ) (sel : ℕ) (hk : k ≤ z) :
    (ACfg.toCfg ⟨X ++ List.replicate k 0, z - k, regs, sel⟩) = ACfg.toCfg ⟨X, z, regs, sel⟩ := by
  simp only [ACfg.toCfg, tape_descend_many X k z regs sel hk]

/-- Reading a pointer cell from a dispatch-point configuration. -/
theorem toCfg_nth (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel j : ℕ) :
    (ACfg.toCfg ⟨X, z, regs, sel⟩).Tape.nth (j : ℤ) = (tape X z regs sel).getD (1 + j) default := by
  simp only [ACfg.toCfg]
  rw [tapeAt_nth]

/-- Cell `1 + |X|` of `tape X z`: the first gap cell, `0`. -/
theorem tape_cell_after (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (hz : 1 ≤ z) :
    (tape X z regs sel).getD (1 + X.length) default = 0 :=
  tape_gap_zero X z regs sel _ (le_refl _) (by omega)

/-- Cell `1 + |X|` of `tape (X ++ [1] ++ Y) z`: `1`. -/
theorem tape_cell_one (X Y : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    (tape (X ++ [1] ++ Y) z regs sel).getD (1 + X.length) default = 1 := by
  rw [tape_ptr_cell _ _ _ _ _ (by simp), List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_refl _)]
  simp

/-- Cell `1 + |X|` of `tape (X ++ [0] ++ Y) z`: `0`. -/
theorem tape_cell_zero (X Y : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    (tape (X ++ [0] ++ Y) z regs sel).getD (1 + X.length) default = 0 := by
  rw [tape_ptr_cell _ _ _ _ _ (by simp), List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_refl _)]
  simp

/-- **An abstract step moves the machine.** Source and target differ at the cell just past the
shorter pointer, so no `AStep` is a zero-step run. -/
theorem astep_ne {a b : ACfg} (h : AStep a b) : a.toCfg ≠ b.toCfg := by
  intro heq
  have hn : ∀ j : ℕ, a.toCfg.Tape.nth (j : ℤ) = b.toCfg.Tape.nth (j : ℤ) := fun j => by rw [heq]
  cases h with
  | sel X z blk u a post q hz _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth, tape_cell_after _ _ _ _ (by omega),
      show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this; exact absurd this (by decide)
  | selFirst X z blk u _ q hz _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth, tape_cell_after _ _ _ _ (by omega),
      show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this; exact absurd this (by decide)
  | inc X m z pre a post _ _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth, show descend X ++ List.replicate m 1
      = X ++ [0] ++ List.replicate m 1 by simp [descend], tape_cell_zero,
      show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this; exact absurd this (by decide)
  | decPos X m z pre a post _ _ _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth, show descend X ++ List.replicate m 1
      = X ++ [0] ++ List.replicate m 1 by simp [descend], tape_cell_zero,
      show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this; exact absurd this (by decide)
  | decZero X m1 m2 z blk u post _ _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth,
      show descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1
      = X ++ [0] ++ (List.replicate m1 1 ++ [0] ++ List.replicate m2 1) by simp [descend],
      tape_cell_zero, show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this
    exact absurd this (by decide)
  | decZeroLast X m1 m2 z blk u _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth,
      show descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1
      = X ++ [0] ++ (List.replicate m1 1 ++ [0] ++ List.replicate m2 1) by simp [descend],
      tape_cell_zero, show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this
    exact absurd this (by decide)
  | cont1 X z regs sel q hz _ _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth, show X ++ [1, 1] = X ++ [1] ++ [1] by simp,
      tape_cell_one, tape_cell_after _ _ _ _ (by omega)] at this; exact absurd this (by decide)
  | cont2 X z regs sel q hz _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth, show X ++ [1, 0, 1, 1] = X ++ [1] ++ [0, 1, 1] by simp,
      tape_cell_one, tape_cell_after _ _ _ _ (by omega)] at this; exact absurd this (by decide)
  | cont0 X z regs sel q hz _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth, show X ++ [1] = X ++ [1] ++ [] by simp,
      tape_cell_one, tape_cell_after _ _ _ _ (by omega)] at this; exact absurd this (by decide)
  | brk1 X m1 m2 z regs sel q _ _ _ _ _ =>
    have := hn X.length; rw [toCfg_nth, toCfg_nth,
      show levels X [m1, m2] ++ [1] = X ++ [0] ++ (List.replicate m1 1 ++ [0] ++ List.replicate m2 1 ++ [1])
        by simp [levels, descend],
      tape_cell_zero, show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this
    exact absurd this (by decide)
  | brkK j hj X ms hms z regs sel q _ _ _ _ _ =>
    have := hn X.length
    obtain ⟨m0, ms', rfl⟩ : ∃ m0 ms', ms = m0 :: ms' := by
      cases ms with
      | nil => simp at hms
      | cons m0 ms' => exact ⟨m0, ms', rfl⟩
    rw [toCfg_nth, toCfg_nth,
      show levels X (m0 :: ms') ++ [1]
        = X ++ [0] ++ (List.replicate m0 1 ++ (levels [] ms' ++ [1])) by
        rw [levels_eq_append X, levels, levels_eq_append (descend [] ++ List.replicate m0 1)]
        simp [descend],
      tape_cell_zero, show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this
    exact absurd this (by decide)
  | brk4 X ms hms z regs sel q _ _ _ _ _ =>
    have := hn X.length
    obtain ⟨m0, ms', rfl⟩ : ∃ m0 ms', ms = m0 :: ms' := by
      cases ms with
      | nil => simp at hms
      | cons m0 ms' => exact ⟨m0, ms', rfl⟩
    rw [toCfg_nth, toCfg_nth,
      show levels X (m0 :: ms') ++ [1]
        = X ++ [0] ++ (List.replicate m0 1 ++ (levels [] ms' ++ [1])) by
        rw [levels_eq_append X, levels, levels_eq_append (descend [] ++ List.replicate m0 1)]
        simp [descend],
      tape_cell_zero, show X ++ [1] = X ++ [1] ++ [] by simp, tape_cell_one] at this
    exact absurd this (by decide)

/-- Reflexive–transitive closure of `AStep`, with the descent identification built in. -/
inductive AReaches : ACfg → ACfg → Prop
  | refl (a : ACfg) : AReaches a a
  | step {a b c : ACfg} : AStep a b → AReaches b c → AReaches a c
  | descend {X : List (Fin 2)} {k z : ℕ} {regs : List ℕ} {sel : ℕ} {c : ACfg} (hk : k ≤ z) :
      AReaches ⟨X ++ List.replicate k 0, z - k, regs, sel⟩ c → AReaches ⟨X, z, regs, sel⟩ c
  | ascend {X : List (Fin 2)} {k z : ℕ} {regs : List ℕ} {sel : ℕ} {c : ACfg} (hk : k ≤ z) :
      AReaches ⟨X, z, regs, sel⟩ c → AReaches ⟨X ++ List.replicate k 0, z - k, regs, sel⟩ c

theorem AReaches.trans {a b c : ACfg} (h1 : AReaches a b) (h2 : AReaches b c) : AReaches a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact AReaches.step hs (ih h2)
  | descend hk _ ih => exact AReaches.descend hk (ih h2)
  | ascend hk _ ih => exact AReaches.ascend hk (ih h2)

theorem AReaches.single {a b : ACfg} (h : AStep a b) : AReaches a b :=
  AReaches.step h (AReaches.refl b)

/-- **Abstract reachability is machine reachability.** -/
theorem areaches_sound {a b : ACfg} (h : AReaches a b) : ReachesM machine a.toCfg b.toCfg := by
  induction h with
  | refl a => exact ReachesM.refl machine _
  | step hs _ ih => exact (astep_sound hs).trans machine ih
  | descend hk _ ih => rw [← toCfg_descend _ _ _ _ _ hk]; exact ih
  | ascend hk _ ih => rw [toCfg_descend _ _ _ _ _ hk]; exact ih

/-! ## What the pointer encodes

Measured: along `1000 ++ 1^m` the walk from `main().0` reaches

    m = 0  3.c.decnz      m = 1  3.d.decnz      m = 2  3.d0.decnz
    m = 3  3.z.decnz      m = 4  1.decnz        m ≥ 5  (not a DAG path)

so the trailing run of `1`s is **not a loop counter — it is the register selector.** Each `SEL`
cycle appends one `1` and moves the selection one register left; after `chainlen(r)` of them the
run is long enough that the cdr lands on the instruction, and that cycle performs it. A register
instruction on `r` therefore costs `chainlen(r) + 1` cycles, which is why 392 of the 483 table
rows are `SEL`.

The consequence for loops: a `while_decnz` body returns to *the same pointer* it started from
(`continue.1` strips exactly what the body's descent added), so the `n` iterations of a loop are
the same finite sequence of rows run `n` times with different register values. The loop lemma
below is therefore an induction on the register, over a body given once.
-/

/-- The gap only ever grows across an abstract step (a descent spends a cell, but every cycle
returns at least that many). -/
theorem astep_gap {a b : ACfg} (h : AStep a b) : a.z ≤ b.z + 1 := by
  cases h <;> simp <;> omega

/-- `AReaches` containing at least one `AStep`. -/
inductive AReachesPos : ACfg → ACfg → Prop
  | step {a b c : ACfg} : AStep a b → AReaches b c → AReachesPos a c
  | descend {X : List (Fin 2)} {k z : ℕ} {regs : List ℕ} {sel : ℕ} {c : ACfg} (hk : k ≤ z) :
      AReachesPos ⟨X ++ List.replicate k 0, z - k, regs, sel⟩ c → AReachesPos ⟨X, z, regs, sel⟩ c
  | ascend {X : List (Fin 2)} {k z : ℕ} {regs : List ℕ} {sel : ℕ} {c : ACfg} (hk : k ≤ z) :
      AReachesPos ⟨X, z, regs, sel⟩ c → AReachesPos ⟨X ++ List.replicate k 0, z - k, regs, sel⟩ c

theorem AReachesPos.toAReaches {a b : ACfg} (h : AReachesPos a b) : AReaches a b := by
  induction h with
  | step hs hr => exact AReaches.step hs hr
  | descend hk _ ih => exact AReaches.descend hk ih
  | ascend hk _ ih => exact AReaches.ascend hk ih

theorem AReachesPos.trans_right {a b c : ACfg} (h1 : AReachesPos a b) (h2 : AReaches b c) :
    AReachesPos a c := by
  induction h1 with
  | step hs hr => exact AReachesPos.step hs (hr.trans h2)
  | descend hk _ ih => exact AReachesPos.descend hk (ih h2)
  | ascend hk _ ih => exact AReachesPos.ascend hk (ih h2)

theorem AReachesPos.trans_left {a b c : ACfg} (h1 : AReaches a b) (h2 : AReachesPos b c) :
    AReachesPos a c := by
  induction h1 with
  | refl => exact h2
  | step hs hr ih => exact AReachesPos.step hs (ih h2).toAReaches
  | descend hk _ ih => exact AReachesPos.descend hk (ih h2)
  | ascend hk _ ih => exact AReachesPos.ascend hk (ih h2)

/-- **A positive abstract run is at least one machine step.** -/
theorem areachespos_sound {a b : ACfg} (h : AReachesPos a b) :
    ∃ m, 1 ≤ m ∧ steps machine m (some a.toCfg) = some b.toCfg := by
  induction h with
  | step hs hr =>
    obtain ⟨m1, h1⟩ := astep_sound hs
    obtain ⟨m2, h2⟩ := areaches_sound hr
    refine ⟨m2 + m1, ?_, by rw [steps_add, h1, h2]⟩
    rcases Nat.eq_zero_or_pos m1 with rfl | hpos
    · exfalso
      rw [steps_zero] at h1
      exact astep_ne hs (Option.some_injective _ h1)
    · omega
  | descend hk _ ih => rw [← toCfg_descend _ _ _ _ _ hk]; exact ih
  | ascend hk _ ih => rw [toCfg_descend _ _ _ _ _ hk]; exact ih

/-- Register-level reachability with the gap abstracted away. The gap is bookkeeping — every
cycle returns to it at least the cells its descent spent — and the only fact any constructor of
`AStep` needs is `2 ≤ z`. So `RReaches` says: from any gap `≥ 2` there is a run to the target
registers ending at some gap `≥ 2`. Above this line no proof mentions the gap again. -/
def RReaches (ip : List (Fin 2)) (rs : List ℕ) (sl : ℕ) (ip' : List (Fin 2)) (rs' : List ℕ)
    (sl' : ℕ) : Prop :=
  ∀ z, 2 ≤ z → ∃ z', 2 ≤ z' ∧ AReaches ⟨ip, z, rs, sl⟩ ⟨ip', z', rs', sl'⟩

theorem RReaches.refl (ip : List (Fin 2)) (rs : List ℕ) (sl : ℕ) : RReaches ip rs sl ip rs sl :=
  fun z hz => ⟨z, hz, AReaches.refl _⟩

theorem RReaches.trans {ip rs sl ip' rs' sl' ip'' rs'' sl''}
    (h1 : RReaches ip rs sl ip' rs' sl') (h2 : RReaches ip' rs' sl' ip'' rs'' sl'') :
    RReaches ip rs sl ip'' rs'' sl'' := by
  intro z hz
  obtain ⟨z', hz', h1'⟩ := h1 z hz
  obtain ⟨z'', hz'', h2'⟩ := h2 z' hz'
  exact ⟨z'', hz'', h1'.trans h2'⟩

/-- **The loop lemma.** A body that returns to its pointer and transforms the registers by `f`,
iterated `n` times. -/
theorem rreaches_iterate (P : List (Fin 2)) (f : List ℕ × ℕ → List ℕ × ℕ)
    (body : ∀ rs : List ℕ × ℕ, RReaches P rs.1 rs.2 P (f rs).1 (f rs).2) :
    ∀ (n : ℕ) (rs : List ℕ × ℕ), RReaches P rs.1 rs.2 P (f^[n] rs).1 (f^[n] rs).2 := by
  intro n
  induction n with
  | zero => intro rs; exact RReaches.refl _ _ _
  | succ n ih =>
    intro rs
    rw [Function.iterate_succ_apply]
    exact (body rs).trans (ih (f rs))

/-! ## Index-based wrappers

The cycle theorems split the register list around the selected register. For the program it is
easier to speak of *index* `k` into a fixed list `rs`; these wrappers do the splitting once. -/

/-- The list with register `k` replaced. -/
def upd (rs : List ℕ) (k : ℕ) (f : ℕ → ℕ) : List ℕ := rs.set k (f (rs.getD k 0))

theorem take_drop_split : ∀ (rs : List ℕ) (k : ℕ), k < rs.length →
    rs = rs.take k ++ rs.getD k 0 :: rs.drop (k + 1) := by
  intro rs
  induction rs with
  | nil => intro k hk; simp at hk
  | cons v rest ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons, List.cons_append,
        List.cons.injEq, true_and]
      exact ih k (by simp at hk; omega)

theorem upd_split : ∀ (rs : List ℕ) (k : ℕ), k < rs.length → ∀ (f : ℕ → ℕ),
    upd rs k f = rs.take k ++ f (rs.getD k 0) :: rs.drop (k + 1) := by
  intro rs
  induction rs with
  | nil => intro k hk; simp at hk
  | cons v rest ih =>
    intro k hk f
    cases k with
    | zero => simp [upd]
    | succ k =>
      simp only [upd, List.getD_cons_succ, List.set_cons_succ, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append, List.cons.injEq, true_and]
      exact ih k (by simp at hk; omega) f

theorem take_drop_split2 : ∀ (rs : List ℕ) (k : ℕ), k + 1 < rs.length →
    rs = rs.take k ++ rs.getD k 0 :: rs.getD (k + 1) 0 :: rs.drop (k + 2) := by
  intro rs
  induction rs with
  | nil => intro k hk; simp at hk
  | cons v rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [List.take_zero, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
        Nat.zero_add, List.drop_succ_cons, List.cons.injEq, true_and]
      exact take_drop_split rest 0 (by simp at hk; omega)
    | succ k =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons, List.cons_append,
        List.cons.injEq, true_and]
      exact ih k (by simp at hk; omega)

@[simp] theorem upd_length (rs : List ℕ) (k : ℕ) (f : ℕ → ℕ) : (upd rs k f).length = rs.length := by
  simp [upd]

/-- `SEL` with the selection at index `k + 1`, moving it to `k`. -/
theorem astep_sel_idx (X : List (Fin 2)) (z : ℕ) (rs : List ℕ) (k : ℕ) (hk : k + 1 < rs.length)
    (q : Fin n) (hz : 3 ≤ z) (hpath : dagPathB machine dag0 X = true)
    (hwalk : dagWalk machine dag0 X = some q)
    (hq : machine q 0 = some (F101.sel, ⟨Dir.right, 0⟩)) (hsafe : IPSafeD DEPTH X) :
    AStep ⟨X, z, rs, k + 1⟩ ⟨X ++ [1], z - 1, rs, k⟩ := by
  have hsplit := take_drop_split2 rs k hk
  have hlen : (rs.take k).length = k := by simp; omega
  have h := AStep.sel X z (rs.take k) (rs.getD k 0) (rs.getD (k + 1) 0) (rs.drop (k + 2)) q hz
    hpath hwalk hq hsafe
  rw [hlen, ← hsplit] at h
  exact h

/-- `SEL` from nothing selected: the selection lands on the last register. -/
theorem astep_selfirst_idx (X : List (Fin 2)) (z : ℕ) (rs : List ℕ) (hrs : 2 ≤ rs.length)
    (q : Fin n) (hz : 3 ≤ z) (hpath : dagPathB machine dag0 X = true)
    (hwalk : dagWalk machine dag0 X = some q)
    (hq : machine q 0 = some (F101.sel, ⟨Dir.right, 0⟩)) (hsafe : IPSafeD DEPTH X) :
    AStep ⟨X, z, rs, rs.length⟩ ⟨X ++ [1], z - 1, rs, rs.length - 1⟩ := by
  obtain ⟨blk, u, rfl⟩ : ∃ blk u, rs = blk ++ [u] := by
    rcases List.eq_nil_or_concat rs with h | ⟨blk, u, h⟩
    · rw [h] at hrs; simp at hrs
    · exact ⟨blk, u, by rw [h, List.concat_eq_append]⟩
  have hblk : blk ≠ [] := by
    intro h; rw [h] at hrs; simp at hrs
  have h := AStep.selFirst X z blk u hblk q hz hpath hwalk hq hsafe
  rw [show (blk ++ [u]).length - 1 = blk.length by simp]
  exact h

/-- `INC` on the selected register `k`. -/
theorem astep_inc_idx (X : List (Fin 2)) (m z : ℕ) (rs : List ℕ) (k : ℕ) (hk0 : 0 < k)
    (hk : k < rs.length) (hz : 2 ≤ z)
    (hpath : dagPathB machine dag0 (descend X ++ List.replicate m 1) = true)
    (hwalk : dagWalk machine dag0 (descend X ++ List.replicate m 1) = some F101.inc)
    (hsafe : IPSafeD DEPTH X) :
    AStep ⟨descend X ++ List.replicate m 1, z, rs, k⟩
          ⟨X ++ [1], z + m, upd rs k (· + 1), rs.length⟩ := by
  have hlen : (rs.take k).length = k := by simp; omega
  have h := AStep.inc X m z (rs.take k) (rs.getD k 0) (rs.drop (k + 1))
    (by intro h; rw [h] at hlen; simp at hlen; omega) hz hpath hwalk hsafe
  rw [hlen] at h
  have e1 := take_drop_split rs k hk
  have e2 := upd_split rs k hk (· + 1)
  have hl : (rs.take k ++ (· + 1) (rs.getD k 0) :: rs.drop (k + 1)).length = rs.length := by
    rw [← e2]; exact upd_length _ _ _
  rw [hl] at h
  rw [e2]
  conv => arg 1; rw [e1]
  exact h

/-- `DECNZ` on the selected register `k`, which is non-zero. -/
theorem astep_dec_idx (X : List (Fin 2)) (m z : ℕ) (rs : List ℕ) (k : ℕ) (hk0 : 0 < k)
    (hk : k < rs.length) (ha : 1 ≤ rs.getD k 0) (hz : 2 ≤ z)
    (hpath : dagPathB machine dag0 (descend X ++ List.replicate m 1) = true)
    (hwalk : dagWalk machine dag0 (descend X ++ List.replicate m 1) = some F101.dec)
    (hsafe : IPSafeD DEPTH X) :
    AStep ⟨descend X ++ List.replicate m 1, z, rs, k⟩
          ⟨X ++ [1], z + 1 + m, upd rs k (· - 1), rs.length⟩ := by
  have hlen : (rs.take k).length = k := by simp; omega
  have h := AStep.decPos X m z (rs.take k) (rs.getD k 0) (rs.drop (k + 1))
    (by intro h; rw [h] at hlen; simp at hlen; omega) ha hz hpath hwalk hsafe
  rw [hlen] at h
  have e1 := take_drop_split rs k hk
  have e2 := upd_split rs k hk (· - 1)
  have hl : (rs.take k ++ (· - 1) (rs.getD k 0) :: rs.drop (k + 1)).length = rs.length := by
    rw [← e2]; exact upd_length _ _ _
  rw [hl] at h
  rw [e2]
  conv => arg 1; rw [e1]
  exact h

/-- `DECNZ` on the selected register `k`, which is zero. The pointer shape is
`descend (descend X ++ 1^m1) ++ 1^m2` and the result is `breakIP 1`. -/
theorem astep_decz_idx (X : List (Fin 2)) (m1 m2 z : ℕ) (rs : List ℕ) (k : ℕ) (hk0 : 0 < k)
    (hk : k < rs.length) (ha : rs.getD k 0 = 0) (hz : 2 ≤ z)
    (hpath : dagPathB machine dag0
      (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = true)
    (hwalk : dagWalk machine dag0
      (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = some F101.dec)
    (hsafe : IPSafeD DEPTH X) :
    AStep ⟨descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1, z, rs, k⟩
          ⟨X ++ [1], z + 1 + m2 + 1 + m1, rs, rs.length⟩ := by
  have hlen : (rs.take k).length = k := by simp; omega
  obtain ⟨blk, u, hbu⟩ : ∃ blk u, rs.take k = blk ++ [u] := by
    rcases List.eq_nil_or_concat (rs.take k) with h | ⟨blk, u, h⟩
    · rw [h] at hlen; simp at hlen; omega
    · exact ⟨blk, u, by rw [h, List.concat_eq_append]⟩
  have hsplit := take_drop_split rs k hk
  rcases Nat.lt_or_ge (k + 1) rs.length with hk1 | hk1
  · have h := AStep.decZero X m1 m2 z blk u (rs.drop (k + 1))
      (by intro h; have := congrArg List.length h; simp at this; omega) hz hpath hwalk hsafe
    rw [← hbu, hlen, ← ha, ← hsplit] at h
    exact h
  · have hdrop : rs.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have h := AStep.decZeroLast X m1 m2 z blk u hz hpath hwalk hsafe
    rw [← hbu, hlen, ← ha, ← hdrop, ← hsplit] at h
    exact h

end BBRank.WeakCollatz.F101
