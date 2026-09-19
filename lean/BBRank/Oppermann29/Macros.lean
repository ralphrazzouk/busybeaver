import BBRank.Oppermann29.Machine29
import BBRank.Core.Copy

/-! Symbolic zipper execution of the actual 29-state Oppermann table. Both contexts and every scan length are arbitrary; native computation is restricted to the finite transition table. The state names below follow the stored table's order (the start state `H5` first), and the gadget states `g0 … g19` sit at indices 1–18 as in the Goldbach gadget. -/

namespace BBRank.Oppermann29

open Turing Multi
open M29 (machine)

abbrev Bit := Fin 2
abbrev State := Fin 29
abbrev ones (n : ℕ) : List Bit := List.replicate n 1
abbrev zeros (n : ℕ) : List Bit := List.replicate n 0

abbrev H5 : State := 0
abbrev G0 : State := 1
abbrev G1 : State := 2
abbrev G2 : State := 3
abbrev G3 : State := 4
abbrev G4 : State := 5
abbrev G5 : State := 6
abbrev G6 : State := 7
abbrev G7 : State := 8
abbrev G8 : State := 9
abbrev G9 : State := 10
abbrev G10 : State := 11
abbrev G11 : State := 12
abbrev G12 : State := 13
abbrev G13 : State := 14
abbrev G14 : State := 15
abbrev G15 : State := 16
abbrev G18 : State := 17
abbrev G19 : State := 18
abbrev COMP : State := 19
abbrev Y : State := 20
abbrev W : State := 21
abbrev H2 : State := 22
abbrev H2b : State := 23
abbrev H3 : State := 24
abbrev H4 : State := 25
abbrev H7 : State := 26
abbrev H8 : State := 27
abbrev H9 : State := 28

def cfg (q : State) (L R : List Bit) : Multi.Cfg 29 2 := ⟨q, Tape.mk₂ L R⟩
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 29 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩
@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

private def tr (q : State) (d : Dir) (w : Bit) : Option (State × Multi.Stmt 2) := some (q, ⟨d, w⟩)

/-- The stored table, row by row (`H5 g0 g1 … H9`). -/
def rows (q : State) (s : Bit) : Option (State × Multi.Stmt 2) :=
  let p := match q.val with
    | 0 => (tr 26 .left 1, tr 0 .right 1)      -- H5
    | 1 => (tr 6 .left 0, tr 2 .right 1)       -- g0 (boot row on 0)
    | 2 => (tr 19 .left 0, tr 3 .right 1)      -- g1
    | 3 => (tr 27 .left 1, tr 4 .right 1)      -- g2 (prime exit fills the separator)
    | 4 => (tr 27 .left 1, tr 5 .left 0)       -- g3
    | 5 => (tr 19 .left 1, tr 6 .left 1)       -- g4
    | 6 => (tr 8 .right 0, tr 6 .left 0)       -- g5
    | 7 => (tr 9 .left 0, tr 8 .left 0)        -- g6
    | 8 => (tr 10 .right 1, tr 8 .left 0)      -- g7
    | 9 => (tr 10 .right 0, tr 9 .left 0)      -- g8
    | 10 => (tr 11 .right 0, tr 17 .right 0)   -- g9 (boot row on 1)
    | 11 => (tr 11 .right 1, tr 12 .right 0)   -- g10
    | 12 => (tr 13 .right 1, tr 12 .right 1)   -- g11
    | 13 => (tr 15 .left 0, tr 14 .left 0)     -- g12
    | 14 => (tr 7 .left 1, tr 14 .left 1)      -- g13
    | 15 => (tr 16 .left 0, tr 15 .left 1)     -- g14
    | 16 => (tr 5 .right 1, tr 17 .left 1)     -- g15
    | 17 => (tr 18 .right 1, tr 17 .left 1)    -- g18
    | 18 => (tr 3 .right 1, tr 18 .right 1)    -- g19
    | 19 => (tr 20 .right 1, tr 19 .right 1)   -- comp
    | 20 => (none, tr 21 .left 0)              -- Y
    | 21 => (tr 1 .right 0, tr 21 .left 1)     -- W
    | 22 => (tr 1 .right 0, tr 23 .right 1)    -- H2
    | 23 => (tr 1 .right 0, tr 24 .right 0)    -- H2b
    | 24 => (tr 25 .right 0, tr 24 .right 1)   -- H3
    | 25 => (tr 0 .right 0, tr 25 .right 1)    -- H4
    | 26 => (tr 27 .left 0, tr 26 .left 1)     -- H7
    | 27 => (tr 28 .left 0, tr 27 .left 1)     -- H8
    | _ => (tr 22 .right 1, tr 28 .left 1)     -- H9
  if s = 0 then p.1 else p.2

theorem machine_rows : ∀ q s, machine q s = rows q s := by native_decide

abbrev Goes (c c' : Multi.Cfg 29 2) := ReachesM machine c c'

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

macro "rowOp" : tactic => `(tactic| simp [machine_rows, rows, tr, H5, G0, G1, G2, G3, G4, G5, G6, G7,
  G8, G9, G10, G11, G12, G13, G14, G15, G18, G19, COMP, Y, W, H2, H2b, H3, H4, H7, H8, H9])
macro "rstepOp" q:term:max w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by rowOp)).trans machine ?_)
macro "lstepOp" q:term:max w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by rowOp)).trans machine ?_)
macro "doneOp" : tactic => `(tactic| exact ReachesM.refl machine _)

end BBRank.Oppermann29
