import BBRank.Oppermann28.Machine28
import BBRank.Core.Copy

/-! Symbolic zipper execution of the actual 28-state Oppermann table. Both contexts and every scan length are arbitrary; native computation is restricted to the finite transition table. The state names below follow the stored table's order (the start state `g18` first); the 29's `g1` is merged into `g9` (`g9` on 1 is the old `g1` on 1), so there is no `G1` abbreviation and the second cell of every candidate is read in `G9`. -/

namespace BBRank.Oppermann28

open Turing Multi
open M28 (machine)

abbrev Bit := Fin 2
abbrev State := Fin 28
abbrev ones (n : ℕ) : List Bit := List.replicate n 1
abbrev zeros (n : ℕ) : List Bit := List.replicate n 0

abbrev G18 : State := 0
abbrev G0 : State := 1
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
abbrev G19 : State := 16
abbrev COMP : State := 17
abbrev Y : State := 18
abbrev W : State := 19
abbrev H2 : State := 20
abbrev H2b : State := 21
abbrev H3 : State := 22
abbrev H4 : State := 23
abbrev H5 : State := 24
abbrev H7 : State := 25
abbrev H8 : State := 26
abbrev H9 : State := 27

def cfg (q : State) (L R : List Bit) : Multi.Cfg 28 2 := ⟨q, Tape.mk₂ L R⟩
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 28 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩
@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

private def tr (q : State) (d : Dir) (w : Bit) : Option (State × Multi.Stmt 2) := some (q, ⟨d, w⟩)

/-- The stored table, row by row (`g18 g0 g2 … H9`). -/
def rows (q : State) (s : Bit) : Option (State × Multi.Stmt 2) :=
  let p := match q.val with
    | 0 => (tr 16 .right 1, tr 0 .left 1)       -- g18 (start state)
    | 1 => (tr 5 .left 0, tr 9 .right 1)        -- g0 (boot row on 0)
    | 2 => (tr 22 .left 0, tr 3 .right 1)       -- g2 (boot row on 0; on 1 the third cell)
    | 3 => (tr 26 .left 1, tr 4 .left 0)        -- g3 (prime exit fills the separator)
    | 4 => (tr 17 .left 1, tr 5 .left 1)        -- g4
    | 5 => (tr 7 .right 0, tr 5 .left 0)        -- g5
    | 6 => (tr 8 .left 0, tr 7 .left 0)         -- g6
    | 7 => (tr 9 .right 1, tr 7 .left 0)        -- g7
    | 8 => (tr 9 .right 0, tr 8 .left 0)        -- g8
    | 9 => (tr 10 .right 0, tr 2 .right 1)      -- g9 on 0 | g1 on 1 (merged)
    | 10 => (tr 10 .right 1, tr 11 .right 0)    -- g10
    | 11 => (tr 12 .right 1, tr 11 .right 1)    -- g11
    | 12 => (tr 14 .left 0, tr 13 .left 0)      -- g12
    | 13 => (tr 6 .left 1, tr 13 .left 1)       -- g13
    | 14 => (tr 15 .left 0, tr 14 .left 1)      -- g14
    | 15 => (tr 4 .right 1, tr 0 .left 1)       -- g15
    | 16 => (tr 2 .right 1, tr 16 .right 1)     -- g19
    | 17 => (tr 18 .right 1, tr 17 .right 1)    -- comp
    | 18 => (none, tr 19 .left 0)               -- Y
    | 19 => (tr 1 .right 0, tr 19 .left 1)      -- W
    | 20 => (tr 1 .right 0, tr 21 .right 1)     -- H2
    | 21 => (tr 1 .right 0, tr 22 .right 0)     -- H2b
    | 22 => (tr 23 .right 0, tr 22 .right 1)    -- H3
    | 23 => (tr 24 .right 0, tr 23 .right 1)    -- H4
    | 24 => (tr 25 .left 1, tr 24 .right 1)     -- H5
    | 25 => (tr 26 .left 0, tr 25 .left 1)      -- H7
    | 26 => (tr 27 .left 0, tr 26 .left 1)      -- H8
    | _ => (tr 20 .right 1, tr 27 .left 1)      -- H9
  if s = 0 then p.1 else p.2

theorem machine_rows : ∀ q s, machine q s = rows q s := by native_decide

abbrev Goes (c c' : Multi.Cfg 28 2) := ReachesM machine c c'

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

macro "rowOp" : tactic => `(tactic| simp [machine_rows, rows, tr, G18, G0, G2, G3, G4, G5, G6, G7,
  G8, G9, G10, G11, G12, G13, G14, G15, G19, COMP, Y, W, H2, H2b, H3, H4, H5, H7, H8, H9])
macro "rstepOp" q:term:max w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by rowOp)).trans machine ?_)
macro "lstepOp" q:term:max w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by rowOp)).trans machine ?_)
macro "doneOp" : tactic => `(tactic| exact ReachesM.refl machine _)

end BBRank.Oppermann28
