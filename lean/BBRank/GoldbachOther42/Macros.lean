import BBRank.GoldbachOther42.Machine42
import BBRank.Core.Copy

/-! Symbolic zipper execution of the actual 42-state table for Goldbach's other conjecture, refined. Both contexts and every scan length are arbitrary; the finite transition table is identified with `rows` by the kernel. State names follow the stored table's order: the gadget states `g0 … g19` (as `G0 … G19`) and the routing states keep their names. -/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

abbrev Bit := Fin 2
abbrev State := Fin 42
abbrev ones (n : ℕ) : List Bit := List.replicate n 1
abbrev zeros (n : ℕ) : List Bit := List.replicate n 0

abbrev G0 : State := 0
abbrev G1 : State := 1
abbrev G2 : State := 2
abbrev G3 : State := 3
abbrev G4 : State := 4
abbrev G5 : State := 5
abbrev G6 : State := 6
abbrev G7 : State := 7
abbrev G8 : State := 8
abbrev G9 : State := 9
abbrev G10 : State := 10
abbrev G11 : State := 11
abbrev G12 : State := 12
abbrev G13 : State := 13
abbrev G14 : State := 14
abbrev G15 : State := 15
abbrev G18 : State := 16
abbrev G19 : State := 17
abbrev R1 : State := 18
abbrev R2 : State := 19
abbrev R3 : State := 20
abbrev R4 : State := 21
abbrev R5 : State := 22
abbrev R6 : State := 23
abbrev R7 : State := 24
abbrev B1 : State := 25
abbrev C1 : State := 26
abbrev C2 : State := 27
abbrev P1 : State := 28
abbrev P2 : State := 29
abbrev S2 : State := 30
abbrev S4 : State := 31
abbrev Q1 : State := 32
abbrev Q2 : State := 33
abbrev Q3 : State := 34
abbrev Q4 : State := 35
abbrev W1 : State := 36
abbrev W2 : State := 37
abbrev W3 : State := 38
abbrev K1 : State := 39
abbrev K2 : State := 40
abbrev RET : State := 41

def cfg (q : State) (L R : List Bit) : Multi.Cfg 42 2 := ⟨q, Tape.mk₂ L R⟩
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 42 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩
@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

private def tr (q : State) (d : Dir) (w : Bit) : Option (State × Multi.Stmt 2) := some (q, ⟨d, w⟩)

/-- The stored table, row by row in the stored order. -/
def rows (q : State) (s : Bit) : Option (State × Multi.Stmt 2) :=
  let p := match q.val with
    | 0 => (tr 18 .right 1, tr 1 .right 1)     -- g0
    | 1 => (tr 26 .left 0, tr 2 .right 1)     -- g1
    | 2 => (tr 18 .left 0, tr 3 .right 1)     -- g2
    | 3 => (tr 18 .left 0, tr 4 .left 0)     -- g3
    | 4 => (tr 26 .left 1, tr 5 .left 1)     -- g4
    | 5 => (tr 7 .right 0, tr 5 .left 0)     -- g5
    | 6 => (tr 8 .left 0, tr 7 .left 0)     -- g6
    | 7 => (tr 9 .right 1, tr 7 .left 0)     -- g7
    | 8 => (tr 9 .right 0, tr 8 .left 0)     -- g8
    | 9 => (tr 10 .right 0, tr 31 .right 1)     -- g9
    | 10 => (tr 10 .right 1, tr 11 .right 0)     -- g10
    | 11 => (tr 12 .right 1, tr 11 .right 1)     -- g11
    | 12 => (tr 14 .left 0, tr 13 .left 0)     -- g12
    | 13 => (tr 6 .left 1, tr 13 .left 1)     -- g13
    | 14 => (tr 15 .left 0, tr 14 .left 1)     -- g14
    | 15 => (tr 4 .right 1, tr 16 .left 1)     -- g15
    | 16 => (tr 17 .right 1, tr 16 .left 1)     -- g18
    | 17 => (tr 2 .right 1, tr 17 .right 1)     -- g19
    | 18 => (tr 19 .right 1, tr 18 .right 1)     -- R1
    | 19 => (tr 20 .right 1, tr 19 .right 1)     -- R2
    | 20 => (tr 21 .right 0, tr 21 .right 0)     -- R3
    | 21 => (tr 22 .right 0, tr 22 .right 0)     -- R4
    | 22 => (tr 23 .right 1, tr 23 .right 1)     -- R5
    | 23 => (tr 24 .right 0, tr 23 .right 0)     -- R6
    | 24 => (tr 25 .left 0, tr 24 .right 0)     -- R7
    | 25 => (tr 25 .left 0, tr 36 .left 1)     -- B1
    | 26 => (tr 27 .right 0, tr 26 .right 1)     -- C1
    | 27 => (tr 31 .right 0, tr 27 .right 1)     -- C2
    | 28 => (tr 29 .left 0, tr 28 .left 1)     -- P1
    | 29 => (tr 35 .left 0, tr 29 .left 1)     -- P2
    | 30 => (tr 39 .left 0, tr 9 .right 0)     -- S2
    | 31 => (tr 32 .right 1, tr 28 .left 0)     -- S4
    | 32 => (tr 33 .right 0, tr 32 .right 1)     -- Q1
    | 33 => (tr 34 .right 1, tr 33 .right 1)     -- Q2
    | 34 => (tr 35 .right 1, tr 28 .left 0)     -- Q3
    | 35 => (tr 36 .left 1, tr 30 .left 1)     -- Q4
    | 36 => (tr 37 .left 0, tr 36 .left 1)     -- W1
    | 37 => (tr 38 .left 0, tr 37 .left 1)     -- W2
    | 38 => (tr 0 .right 0, tr 38 .left 1)     -- W3
    | 39 => (tr 41 .right 1, tr 40 .left 1)     -- K1
    | 40 => (tr 41 .right 1, none)     -- K2
    | _ => (tr 18 .right 0, tr 41 .right 1)     -- RET
  if s = 0 then p.1 else p.2

theorem machine_rows : ∀ q s, machine q s = rows q s := by decide!

theorem halt_iff (q : State) (s : Bit) : machine q s = none ↔ q = 40 ∧ s = 1 := by
  have h : ∀ q s, rows q s = none ↔ q = 40 ∧ s = 1 := by decide!
  rw [machine_rows]
  exact h q s

abbrev Goes (c c' : Multi.Cfg 42 2) := ReachesM machine c c'

theorem stepR {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.right, w⟩)) :
    Multi.step machine (cfg q L (a :: R)) = some (cfg q' (w :: L) R) := by
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', Tape.write, Tape.move, h]

theorem stepL {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.left, w⟩)) :
    Multi.step machine (lcfg q (a :: L) R) = some (lcfg q' L (w :: R)) := by
  simp [Multi.step, lcfg, Tape.write, Tape.move, h]

theorem goR {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.right, w⟩)) :
    Goes (cfg q L (a :: R)) (cfg q' (w :: L) R) := ReachesM.of_step machine (stepR L R h)

theorem goL {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.left, w⟩)) :
    Goes (lcfg q (a :: L) R) (lcfg q' L (w :: R)) := ReachesM.of_step machine (stepL L R h)

theorem replicate_cons (n : ℕ) (a : Bit) (R : List Bit) :
    List.replicate n a ++ a :: R = a :: (List.replicate n a ++ R) := by
  induction n <;> simp_all [List.replicate_succ]

@[simp] theorem ones_cons (n : ℕ) (R : List Bit) : ones n ++ 1 :: R = ones (n + 1) ++ R := by
  simp only [ones, List.replicate_succ, List.cons_append, replicate_cons]
@[simp] theorem zeros_cons (n : ℕ) (R : List Bit) : zeros n ++ 0 :: R = zeros (n + 1) ++ R := by
  simp only [zeros, List.replicate_succ, List.cons_append, replicate_cons]
@[simp] theorem ones_append (a b : ℕ) (L : List Bit) :
    ones a ++ (ones b ++ L) = ones (a + b) ++ L := by
  rw [← List.append_assoc, ← List.replicate_add]
theorem ones_snoc (n : ℕ) : ones n ++ [1] = ones (n + 1) := (List.replicate_succ' n 1).symm
theorem zeros_append (a b : ℕ) : zeros a ++ zeros b = zeros (a + b) := (List.replicate_add a b 0).symm

theorem sweepR (q : State) (a w : Bit) (h : machine q a = some (q, ⟨.right, w⟩))
    (n : ℕ) (L R : List Bit) :
    Goes (cfg q L (List.replicate n a ++ R)) (cfg q (List.replicate n w ++ L) R) := by
  induction n generalizing L with
  | zero => exact ReachesM.refl _ _
  | succ n ih =>
    have h1 := goR L (List.replicate n a ++ R) h
    have h2 := ih (w :: L)
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using h1.trans machine h2

theorem sweepL (q : State) (a w : Bit) (h : machine q a = some (q, ⟨.left, w⟩))
    (n : ℕ) (L R : List Bit) :
    Goes (lcfg q (List.replicate n a ++ L) R) (lcfg q L (List.replicate n w ++ R)) := by
  induction n generalizing R with
  | zero => exact ReachesM.refl _ _
  | succ n ih =>
    have h1 := goL (List.replicate n a ++ L) R h
    have h2 := ih (w :: R)
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using h1.trans machine h2

abbrev scanR (q : State) (a : Bit) (h : machine q a = some (q, ⟨.right, a⟩)) := sweepR q a a h
abbrev scanL (q : State) (a : Bit) (h : machine q a = some (q, ⟨.left, a⟩)) := sweepL q a a h

/-! Blank tails: equalities for genuine infinite blank tape, with no finite cutoff. -/

@[simp] theorem blank_replicate (z : ℕ) :
    ListBlank.mk (List.replicate z (0 : Bit)) = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨z, rfl⟩)
@[simp] theorem blank_zero_cons :
    (ListBlank.mk ([] : List Bit)).cons 0 = ListBlank.mk [] := blank_replicate 1
@[simp] theorem blank_append_nil (l : List Bit) :
    ListBlank.append l (ListBlank.mk []) = ListBlank.mk l := by
  rw [ListBlank.append_mk, List.append_nil]

macro "rowGo" : tactic => `(tactic| simp [machine_rows, rows, tr, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G18, G19, R1, R2, R3, R4, R5, R6, R7, B1, C1, C2, P1, P2, S2, S4, Q1, Q2, Q3, Q4, W1, W2, W3, K1, K2, RET])
macro "rstepGo" q:term:max w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by rowGo)).trans machine ?_)
macro "lstepGo" q:term:max w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by rowGo)).trans machine ?_)
macro "doneGo" : tactic => `(tactic| exact ReachesM.refl machine _)
macro "castGo" : tactic => `(tactic| refine ReachesM.cast machine (ReachesM.refl machine _) ?_)
macro "blankGo" : tactic => `(tactic|
  (simp only [cfg, Tape.mk₂, ones, zeros, List.replicate_succ, List.replicate_zero,
    ← ListBlank.append_mk, ← ListBlank.cons_mk, blank_replicate, blank_zero_cons,
    ListBlank.append, blank_append_nil]; try rfl))

end BBRank.GoldbachOther42
