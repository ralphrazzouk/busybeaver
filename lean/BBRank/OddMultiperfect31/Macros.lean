import BBRank.OddMultiperfect31.Machine31
import BBRank.Core.Copy

/-! Symbolic zipper execution of the actual 31-state table. Both contexts and every scan length are arbitrary; native computation is restricted to the finite transition table. -/

namespace BBRank.OddMultiperfect31

open Turing Multi
open M31 (machine)

abbrev Bit := Fin 2
abbrev State := Fin 31
abbrev ones (n : ℕ) : List Bit := List.replicate n 1
abbrev zeros (n : ℕ) : List Bit := List.replicate n 0

def cfg (q : State) (L R : List Bit) : Multi.Cfg 31 2 := ⟨q, Tape.mk₂ L R⟩
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 31 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩
@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

private def tr (q : State) (d : Dir) (w : Bit) : Option (State × Multi.Stmt 2) := some (q, ⟨d, w⟩)

def rows (q : State) (s : Bit) : Option (State × Multi.Stmt 2) :=
  let p := match q.val with
    | 0 => (tr 2 .left 1, tr 1 .right 1)     -- g2
    | 1 => (tr 21 .left 0, tr 2 .left 0)     -- g3
    | 2 => (tr 4 .left 1, tr 5 .left 1)     -- g4
    | 3 => (tr 5 .left 0, tr 4 .left 0)     -- g6
    | 4 => (tr 6 .right 1, tr 4 .left 0)     -- g7
    | 5 => (tr 6 .right 0, tr 5 .left 0)     -- g8
    | 6 => (tr 7 .right 0, tr 27 .right 0)     -- g9
    | 7 => (tr 7 .right 1, tr 8 .right 0)     -- g10
    | 8 => (tr 9 .right 1, tr 8 .right 1)     -- g11
    | 9 => (tr 11 .left 0, tr 10 .left 0)     -- g12
    | 10 => (tr 3 .left 1, tr 10 .left 1)     -- g13
    | 11 => (tr 12 .left 0, tr 11 .left 1)     -- g14
    | 12 => (tr 16 .left 0, tr 13 .left 1)     -- g15
    | 13 => (tr 14 .right 1, tr 13 .left 1)     -- g18
    | 14 => (tr 26 .right 1, tr 14 .right 1)     -- g19
    | 15 => (tr 14 .right 0, tr 16 .left 0)     -- ADV
    | 16 => (tr 17 .left 0, tr 16 .left 1)     -- SUB
    | 17 => (tr 18 .right 0, tr 17 .left 1)     -- SL
    | 18 => (tr 23 .left 0, tr 19 .right 0)     -- ERASE
    | 19 => (tr 20 .right 0, tr 19 .right 1)     -- SR
    | 20 => (tr 15 .left 1, tr 20 .right 1)     -- CR
    | 21 => (tr 22 .left 0, tr 21 .left 1)     -- BACK
    | 22 => (none, tr 24 .left 1)     -- FINAL
    | 23 => (tr 23 .left 1, tr 29 .right 1)     -- F1
    | 24 => (tr 25 .left 1, tr 24 .left 1)     -- SEEK
    | 25 => (tr 25 .left 1, tr 2 .left 1)     -- FILL
    | 26 => (tr 28 .left 1, tr 0 .right 1)     -- NEWMARK
    | 27 => (tr 14 .right 0, tr 27 .right 1)     -- RIGHT
    | 28 => (tr 26 .right 0, tr 28 .left 1)     -- BACK_N
    | 29 => (tr 29 .right 0, tr 30 .right 0)     -- F2
    | _ => (tr 30 .right 0, tr 19 .right 0)     -- F3
  if s = 0 then p.1 else p.2

theorem machine_rows : ∀ q s, machine q s = rows q s := by decide!

theorem halt_iff (q : State) (s : Bit) : machine q s = none ↔ q = 22 ∧ s = 0 := by
  have h : ∀ q s, machine q s = none ↔ q = 22 ∧ s = 0 := by decide!
  exact h q s

abbrev Goes (c c' : Multi.Cfg 31 2) := ReachesM machine c c'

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

macro "row31" : tactic => `(tactic| simp [machine_rows, rows, tr])
macro "rstep31" q:num w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by row31)).trans machine ?_)
macro "lstep31" q:num w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by row31)).trans machine ?_)
macro "done31" : tactic => `(tactic| exact ReachesM.refl machine _)

end BBRank.OddMultiperfect31
