import BBRank.OddPerfect43.Machine43
import BBRank.Core.Copy

/-!
# Symbolic execution of the actual hand-built 43-state machine

The two zipper views below denote `Multi.Cfg 43 2` configurations on mathlib's infinite blank tape, not a bounded simulator. All scan lengths and surrounding lists are arbitrary. The sole native computation checks the finite transition table; execution proofs use induction and `Multi.ReachesM`.
-/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

abbrev Bit := Fin 2
abbrev State := Fin 43
abbrev ones (n : ℕ) : List Bit := List.replicate n 1

/-- Left list is nearest-cell first; the right list includes the head. -/
def cfg (q : State) (L R : List Bit) : Multi.Cfg 43 2 :=
  ⟨q, Tape.mk₂ L R⟩

/-- The dual view: the left list includes the head; the right list excludes it. -/
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 43 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩

@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

private def tr (q : State) (d : Dir) (w : Bit) : Option (State × Multi.Stmt 2) :=
  some (q, ⟨d, w⟩)

/-- A readable version of the generated table, including the *merged* rows. -/
def rows (q : State) (s : Bit) : Option (State × Multi.Stmt 2) :=
  let p : Option (State × Multi.Stmt 2) × Option (State × Multi.Stmt 2) :=
    match q.val with
    | 0 => (tr 32 .right 0, tr 20 .right 0)
    | 1 => (tr 8 .right 0, tr 2 .right 0)
    | 2 => (tr 3 .right 0, tr 2 .right 1)
    | 3 => (tr 4 .left 1, tr 3 .right 1)
    | 4 => (tr 5 .right 0, tr 6 .left 0)
    | 5 => (tr 10 .left 0, tr 5 .right 1)
    | 6 => (tr 7 .left 0, tr 6 .left 1)
    | 7 => (tr 1 .right 1, tr 7 .left 1)
    | 8 => (tr 9 .right 0, tr 11 .right 1)
    | 9 => (tr 24 .left 0, tr 10 .left 1)
    | 10 => (tr 16 .left 0, tr 6 .left 0)
    | 11 => (tr 12 .right 1, tr 11 .right 1)
    | 12 => (tr 14 .left 0, tr 12 .right 1)
    | 13 => (tr 30 .right 0, tr 13 .left 1)
    | 14 => (tr 15 .left 0, tr 13 .left 0)
    | 15 => (tr 1 .right 0, tr 15 .left 1)
    | 16 => (tr 17 .left 0, tr 16 .left 1)
    | 17 => (tr 18 .left 0, tr 17 .left 1)
    | 18 => (tr 20 .right 0, tr 19 .left 1)
    | 19 => (tr 0 .right 0, tr 19 .left 1)
    | 20 => (tr 21 .right 0, tr 20 .right 1)
    | 21 => (tr 22 .right 0, tr 21 .right 1)
    | 22 => (tr 23 .right 1, tr 22 .right 1)
    | 23 => (tr 14 .left 0, tr 16 .left 0)
    | 24 => (tr 24 .left 0, tr 25 .left 1)
    | 25 => (tr 26 .left 0, tr 25 .left 1)
    | 26 => (tr 29 .right 0, tr 27 .left 0)
    | 27 => (none, tr 28 .left 0)
    | 28 => (tr 29 .right 0, tr 28 .left 0)
    | 29 => (tr 29 .right 0, tr 30 .left 1)
    | 30 => (tr 0 .left 1, tr 14 .left 0)
    | 31 => (tr 15 .left 0, tr 32 .right 0)
    | 32 => (tr 33 .right 0, tr 32 .right 1)
    | 33 => (tr 34 .right 0, tr 34 .right 0)
    | 34 => (tr 35 .left 1, tr 34 .right 1)
    | 35 => (tr 36 .left 0, tr 35 .left 1)
    | 36 => (tr 37 .left 0, tr 37 .left 0)
    | 37 => (tr 38 .left 0, tr 37 .left 1)
    | 38 => (tr 39 .left 0, tr 38 .left 1)
    | 39 => (tr 40 .left 1, tr 39 .left 1)
    | 40 => (tr 41 .right 1, tr 41 .right 1)
    | 41 => (tr 42 .right 0, tr 41 .right 1)
    | _ => (tr 31 .right 1, tr 42 .right 1)
  if s = 0 then p.1 else p.2

theorem machine_rows : ∀ q s, machine q s = rows q s := by native_decide

/-- This machine has exactly one undefined transition. -/
theorem halt_iff (q : State) (s : Bit) : machine q s = none ↔ q = 27 ∧ s = 0 := by
  have h : ∀ q s, machine q s = none ↔ q = 27 ∧ s = 0 := by native_decide
  exact h q s

theorem stepR {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.right, w⟩)) :
    Multi.step machine (cfg q L (a :: R)) = some (cfg q' (w :: L) R) := by
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', Tape.write, Tape.move, h]

theorem stepL {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.left, w⟩)) :
    Multi.step machine (lcfg q (a :: L) R) = some (lcfg q' L (w :: R)) := by
  simp [Multi.step, lcfg, Tape.write, Tape.move, h]

abbrev Goes (c c' : Multi.Cfg 43 2) := ReachesM machine c c'

theorem goR {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.right, w⟩)) :
    Goes (cfg q L (a :: R)) (cfg q' (w :: L) R) :=
  ReachesM.of_step machine (stepR L R h)

theorem goL {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.left, w⟩)) :
    Goes (lcfg q (a :: L) R) (lcfg q' L (w :: R)) :=
  ReachesM.of_step machine (stepL L R h)

theorem replicate_cons (n : ℕ) (a : Bit) (R : List Bit) :
    List.replicate n a ++ a :: R = a :: (List.replicate n a ++ R) := by
  induction n <;> simp_all [List.replicate_succ]

@[simp] theorem ones_cons (n : ℕ) (R : List Bit) :
    ones n ++ 1 :: R = ones (n + 1) ++ R := by
  simp only [ones, List.replicate_succ, List.cons_append, replicate_cons]

/-- Cross an arbitrarily long constant block to the right. -/
theorem scanR (q : State) (a : Bit) (h : machine q a = some (q, ⟨.right, a⟩))
    (n : ℕ) (L R : List Bit) :
    Goes (cfg q L (List.replicate n a ++ R)) (cfg q (List.replicate n a ++ L) R) := by
  induction n generalizing L with
  | zero => exact ReachesM.refl _ _
  | succ n ih =>
    have h1 := goR L (List.replicate n a ++ R) h
    have h2 := ih (a :: L)
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using h1.trans machine h2

/-- Cross an arbitrarily long constant block to the left. -/
theorem scanL (q : State) (a : Bit) (h : machine q a = some (q, ⟨.left, a⟩))
    (n : ℕ) (L R : List Bit) :
    Goes (lcfg q (List.replicate n a ++ L) R) (lcfg q L (List.replicate n a ++ R)) := by
  induction n generalizing R with
  | zero => exact ReachesM.refl _ _
  | succ n ih =>
    have h1 := goL (List.replicate n a ++ L) R h
    have h2 := ih (a :: R)
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using h1.trans machine h2

/-- Evaluate a concrete row without unfolding the table parser. -/
macro "row" : tactic => `(tactic| simp [machine_rows, rows, tr])

end BBRank.OddPerfect43
