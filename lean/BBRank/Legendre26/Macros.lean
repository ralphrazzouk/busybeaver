import BBRank.Legendre26.Machine26
import BBRank.Core.Copy

/-! Symbolic zipper execution of the actual 26-state table. Both contexts and every scan length are arbitrary; native computation is restricted to the finite transition table.

State indices (from `M26.stateNames`): g18 = 0, g0 = 1, g3 = 2, g4 = 3, g5 = 4, g6 = 5, g7 = 6, g8 = 7, g9 = 8, g10 = 9, g11 = 10, g12 = 11, g13 = 12, g14 = 13, g15 = 14, g19 = 15, comp = 16, Y = 17, W = 18, H2 = 19, H3 = 20, H4 = 21, H6 = 22, H7 = 23, H8 = 24, H9 = 25. Relative to the verified 29-state table, `g1` has been merged into `g9` (row on 1), `g2` into `H6` (row on 1) and `H5` into `g19`; `g0` on 0 is the boot row. -/

namespace BBRank.Legendre26

open Turing Multi
open M26 (machine)

abbrev Bit := Fin 2
abbrev State := Fin 26
abbrev ones (n : ℕ) : List Bit := List.replicate n 1
abbrev zeros (n : ℕ) : List Bit := List.replicate n 0

def cfg (q : State) (L R : List Bit) : Multi.Cfg 26 2 := ⟨q, Tape.mk₂ L R⟩
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 26 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩
@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

private def tr (q : State) (d : Dir) (w : Bit) : Option (State × Multi.Stmt 2) := some (q, ⟨d, w⟩)

def rows (q : State) (s : Bit) : Option (State × Multi.Stmt 2) :=
  let p := match q.val with
    | 0 => (tr 15 .right 1, tr 0 .left 1)
    | 1 => (tr 25 .left 0, tr 8 .right 1)
    | 2 => (tr 24 .left 1, tr 3 .left 0)
    | 3 => (tr 16 .left 1, tr 4 .left 1)
    | 4 => (tr 6 .right 0, tr 4 .left 0)
    | 5 => (tr 7 .left 0, tr 6 .left 0)
    | 6 => (tr 8 .right 1, tr 6 .left 0)
    | 7 => (tr 8 .right 0, tr 7 .left 0)
    | 8 => (tr 9 .right 0, tr 22 .right 1)
    | 9 => (tr 9 .right 1, tr 10 .right 0)
    | 10 => (tr 11 .right 1, tr 10 .right 1)
    | 11 => (tr 13 .left 0, tr 12 .left 0)
    | 12 => (tr 5 .left 1, tr 12 .left 1)
    | 13 => (tr 14 .left 0, tr 13 .left 1)
    | 14 => (tr 3 .right 1, tr 0 .left 1)
    | 15 => (tr 22 .right 1, tr 15 .right 1)
    | 16 => (tr 17 .right 1, tr 16 .right 1)
    | 17 => (none, tr 18 .left 0)
    | 18 => (tr 1 .right 0, tr 18 .left 1)
    | 19 => (tr 1 .right 0, tr 20 .right 0)
    | 20 => (tr 21 .right 0, tr 20 .right 1)
    | 21 => (tr 15 .right 0, tr 21 .right 1)
    | 22 => (tr 23 .left 1, tr 2 .right 1)
    | 23 => (tr 24 .left 0, tr 23 .left 1)
    | 24 => (tr 25 .left 0, tr 24 .left 1)
    | _ => (tr 19 .right 1, tr 25 .left 1)
  if s = 0 then p.1 else p.2

theorem machine_rows : ∀ q s, machine q s = rows q s := by native_decide

theorem halt_iff (q : State) (s : Bit) : machine q s = none ↔ q = 17 ∧ s = 0 := by
  have h : ∀ q s, machine q s = none ↔ q = 17 ∧ s = 0 := by native_decide
  exact h q s

abbrev Goes (c c' : Multi.Cfg 26 2) := ReachesM machine c c'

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

macro "row26" : tactic => `(tactic| simp [machine_rows, rows, tr])
macro "rstep26" q:num w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by row26)).trans machine ?_)
macro "lstep26" q:num w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by row26)).trans machine ?_)
macro "done26" : tactic => `(tactic| exact ReachesM.refl machine _)

end BBRank.Legendre26
