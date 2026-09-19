import BBRank.Zaremba76.Rows
import BBRank.Core.Copy

/-! Symbolic zipper execution of the actual 76-state table. Both contexts and every scan length are arbitrary; native computation is restricted to the finite transition table. -/

namespace BBRank.Zaremba76

open Turing Multi
open M76 (machine)

abbrev ones (n : ℕ) : List Bit := List.replicate n 1
abbrev zeros (n : ℕ) : List Bit := List.replicate n 0

/-- Head on `R.head`; `L` lists the cells to the left, nearest first. -/
def cfg (q : State) (L R : List Bit) : Multi.Cfg 76 2 := ⟨q, Tape.mk₂ L R⟩
/-- Head on `L.headI`; `R` lists the cells to the right, nearest first. -/
def lcfg (q : State) (L R : List Bit) : Multi.Cfg 76 2 :=
  ⟨q, ⟨L.headI, ListBlank.mk L.tail, ListBlank.mk R⟩⟩
@[simp] theorem lcfg_cons (q : State) (a : Bit) (L R : List Bit) :
    lcfg q (a :: L) R = cfg q L (a :: R) := rfl

abbrev Goes (c c' : Multi.Cfg 76 2) := ReachesM machine c c'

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

@[simp] theorem ones_append (a b : ℕ) (L : List Bit) :
    ones a ++ (ones b ++ L) = ones (a + b) ++ L := by
  rw [← List.append_assoc, ← List.replicate_add]
@[simp] theorem zeros_append (a b : ℕ) (L : List Bit) :
    zeros a ++ (zeros b ++ L) = zeros (a + b) ++ L := by
  rw [← List.append_assoc, ← List.replicate_add]

abbrev scanR (q : State) (a : Bit) (h : machine q a = some (q, ⟨.right, a⟩)) := sweepR q a a h
abbrev scanL (q : State) (a : Bit) (h : machine q a = some (q, ⟨.left, a⟩)) := sweepL q a a h

/-- Replace the first transition by an equal transition, provided the given run takes at least one step. -/
theorem goes_of_step_eq {a b c : Multi.Cfg 76 2}
    (hs : Multi.step machine a = Multi.step machine b) (hne : b ≠ c) (h : Goes b c) : Goes a c := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => exact False.elim (hne (Option.some.inj hm))
  | succ m =>
    refine ⟨m + 1, ?_⟩
    simpa only [steps_succ, Option.some_bind, hs] using hm

theorem goes_positive {c c' : Multi.Cfg 76 2} (h : Goes c c') (hne : c.q ≠ c'.q) :
    ∃ m, 1 ≤ m ∧ steps machine m (some c) = some c' := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => exact False.elim (hne (congrArg Multi.Cfg.q (Option.some.inj hm)))
  | succ m => exact ⟨m + 1, by omega, hm⟩

macro "row76" : tactic => `(tactic| simp [machine_rows, rows, tr])
macro "rstep76" q:num w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by row76)).trans machine ?_)
macro "lstep76" q:num w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by row76)).trans machine ?_)
macro "done76" : tactic => `(tactic| exact ReachesM.refl machine _)

end BBRank.Zaremba76
