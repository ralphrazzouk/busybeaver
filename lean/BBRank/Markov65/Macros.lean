import BBRank.Markov65.Machine65
import BBRank.Core.Oneoff

/-! Symbolic execution of the complete packed table. Only the finite row identity is discharged by native computation; scan lengths and both tape contexts are arbitrary. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

abbrev Bit := Fin 2
abbrev State := Fin 65
abbrev ones (n : ℕ) : List Bit := List.replicate n 1
abbrev zeros (n : ℕ) : List Bit := List.replicate n 0

def cfg (q : State) (L R : List Bit) : Multi.Cfg 65 2 := ⟨q, Tape.mk₂ L R⟩
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 65 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩
@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

private def tr (q : State) (d : Dir) (w : Bit) : Option (State × Multi.Stmt 2) := some (q, ⟨d, w⟩)

def rows (q : State) (s : Bit) : Option (State × Multi.Stmt 2) :=
  let p := match q.val with
    | 0 => (tr 53 .right 1, tr 0 .right 1)
    | 1 => (tr 15 .right 0, tr 1 .left 1)
    | 2 => (tr 6 .right 1, tr 2 .left 1)
    | 3 => (tr 2 .left 0, tr 3 .left 1)
    | 4 => (tr 1 .left 0, tr 4 .left 1)
    | 5 => (tr 61 .right 0, tr 5 .right 1)
    | 6 => (tr 4 .left 0, tr 5 .right 0)
    | 7 => (tr 16 .right 1, tr 7 .left 1)
    | 8 => (tr 7 .left 0, tr 8 .left 1)
    | 9 => (tr 18 .left 0, tr 8 .left 0)
    | 10 => (tr 18 .left 0, tr 9 .right 1)
    | 11 => (tr 18 .left 0, tr 10 .right 1)
    | 12 => (tr 9 .right 1, tr 12 .right 1)
    | 13 => (tr 11 .right 1, tr 13 .right 1)
    | 14 => (tr 12 .right 0, tr 14 .right 1)
    | 15 => (tr 23 .right 0, tr 14 .right 0)
    | 16 => (tr 57 .right 0, tr 51 .right 0)
    | 17 => (tr 19 .right 1, tr 17 .left 1)
    | 18 => (tr 17 .left 1, tr 18 .left 0)
    | 19 => (tr 48 .right 0, tr 19 .right 1)
    | 20 => (tr 6 .right 0, tr 20 .left 1)
    | 21 => (tr 39 .right 0, tr 21 .left 1)
    | 22 => (tr 49 .left 1, tr 39 .right 1)
    | 23 => (tr 22 .right 0, tr 23 .left 1)
    | 24 => (tr 50 .left 0, tr 23 .left 0)
    | 25 => (tr 24 .left 0, tr 25 .left 1)
    | 26 => (tr 57 .left 1, tr 25 .left 0)
    | 27 => (tr 26 .right 0, tr 27 .right 1)
    | 28 => (tr 39 .right 1, tr 28 .left 1)
    | 29 => (tr 28 .left 0, tr 29 .left 1)
    | 30 => (tr 29 .left 0, tr 30 .left 1)
    | 31 => (tr 46 .left 0, tr 30 .left 0)
    | 32 => (tr 31 .right 1, tr 32 .right 1)
    | 33 => (tr 32 .right 0, tr 33 .right 1)
    | 34 => (tr 33 .right 0, tr 34 .right 1)
    | 35 => (tr 38 .right 0, tr 35 .right 1)
    | 36 => (tr 35 .right 0, tr 36 .right 1)
    | 37 => (tr 41 .left 0, tr 36 .right 0)
    | 38 => (tr 46 .left 0, tr 37 .left 1)
    | 39 => (tr 38 .left 1, tr 34 .right 0)
    | 40 => (tr 21 .left 0, tr 40 .left 1)
    | 41 => (tr 40 .left 0, tr 41 .left 1)
    | 42 => (tr 20 .left 1, tr 42 .left 1)
    | 43 => (tr 42 .left 1, tr 43 .left 1)
    | 44 => (tr 43 .left 0, tr 44 .left 1)
    | 45 => (tr 42 .left 0, tr 45 .left 1)
    | 46 => (tr 59 .right 1, tr 44 .left 1)
    | 47 => (tr 55 .left 1, none)
    | 48 => (tr 49 .right 0, tr 59 .right 1)
    | 49 => (tr 49 .right 1, tr 26 .left 1)
    | 50 => (tr 16 .right 0, tr 50 .left 1)
    | 51 => (tr 52 .right 0, tr 51 .right 1)
    | 52 => (tr 0 .right 0, tr 13 .right 1)
    | 53 => (tr 1 .right 1, tr 54 .right 1)
    | 54 => (tr 47 .right 0, tr 47 .right 0)
    | 55 => (tr 56 .left 0, tr 60 .left 1)
    | 56 => (tr 8 .left 0, tr 56 .left 1)
    | 57 => (tr 58 .left 0, tr 27 .right 1)
    | 58 => (tr 1 .left 0, tr 19 .right 0)
    | 59 => (tr 59 .right 0, tr 47 .right 1)
    | 60 => (tr 60 .left 0, tr 64 .left 1)
    | 61 => (tr 62 .left 0, tr 61 .right 1)
    | 62 => (tr 2 .left 0, tr 63 .left 0)
    | 63 => (tr 2 .left 0, tr 3 .left 0)
    | _ => (tr 63 .right 0, tr 45 .left 1)
  if s = 0 then p.1 else p.2

theorem machine_rows : ∀ q s, machine q s = rows q s := by decide!

theorem halt_iff (q : State) (s : Bit) : machine q s = none ↔ q = 47 ∧ s = 1 := by
  have h : ∀ q s, rows q s = none ↔ q = 47 ∧ s = 1 := by decide!
  rw [machine_rows]
  exact h q s

abbrev Goes (c c' : Multi.Cfg 65 2) := ReachesM machine c c'

def Runs (t : ℕ) (c c' : Multi.Cfg 65 2) : Prop := steps machine t (some c) = some c'

theorem Runs.refl (c : Multi.Cfg 65 2) : Runs 0 c c := rfl

theorem Runs.trans {t u : ℕ} {a b c : Multi.Cfg 65 2} (h : Runs t a b) (h' : Runs u b c) :
    Runs (u + t) a c := by unfold Runs at *; rw [steps_add, h, h']

theorem Runs.goes {t : ℕ} {a b : Multi.Cfg 65 2} (h : Runs t a b) : Goes a b := ⟨t, h⟩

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

theorem runR {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.right, w⟩)) : Runs 1 (cfg q L (a :: R)) (cfg q' (w :: L) R) := by
  unfold Runs
  rw [steps_succ, steps_zero, Option.some_bind, stepR L R h]

theorem runL {q q' : State} {a w : Bit} (L R : List Bit)
    (h : machine q a = some (q', ⟨.left, w⟩)) : Runs 1 (lcfg q (a :: L) R) (lcfg q' L (w :: R)) := by
  unfold Runs
  rw [steps_succ, steps_zero, Option.some_bind, stepL L R h]

theorem sweepR_time (q : State) (a w : Bit) (h : machine q a = some (q, ⟨.right, w⟩))
    (n : ℕ) (L R : List Bit) :
    Runs n (cfg q L (List.replicate n a ++ R)) (cfg q (List.replicate n w ++ L) R) := by
  induction n generalizing L with
  | zero => exact Runs.refl _
  | succ n ih =>
    have h1 := runR L (List.replicate n a ++ R) h
    have h2 := ih (w :: L)
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using h1.trans h2

theorem sweepL_time (q : State) (a w : Bit) (h : machine q a = some (q, ⟨.left, w⟩))
    (n : ℕ) (L R : List Bit) :
    Runs n (lcfg q (List.replicate n a ++ L) R) (lcfg q L (List.replicate n w ++ R)) := by
  induction n generalizing R with
  | zero => exact Runs.refl _
  | succ n ih =>
    have h1 := runL (List.replicate n a ++ L) R h
    have h2 := ih (w :: R)
    simpa only [List.replicate_succ, List.cons_append, replicate_cons] using h1.trans h2

theorem sweepR (q : State) (a w : Bit) (h : machine q a = some (q, ⟨.right, w⟩))
    (n : ℕ) (L R : List Bit) :
    Goes (cfg q L (List.replicate n a ++ R)) (cfg q (List.replicate n w ++ L) R) :=
  (sweepR_time q a w h n L R).goes

theorem sweepL (q : State) (a w : Bit) (h : machine q a = some (q, ⟨.left, w⟩))
    (n : ℕ) (L R : List Bit) :
    Goes (lcfg q (List.replicate n a ++ L) R) (lcfg q L (List.replicate n w ++ R)) :=
  (sweepL_time q a w h n L R).goes

abbrev scanR (q : State) (a : Bit) (h : machine q a = some (q, ⟨.right, a⟩)) := sweepR q a a h
abbrev scanL (q : State) (a : Bit) (h : machine q a = some (q, ⟨.left, a⟩)) := sweepL q a a h

macro "row65" : tactic => `(tactic| simp [machine_rows, rows, tr])
macro "rstep65" q:num w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by row65)).trans machine ?_)
macro "lstep65" q:num w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by row65)).trans machine ?_)
macro "done65" : tactic => `(tactic| exact ReachesM.refl machine _)

end BBRank.Markov65
