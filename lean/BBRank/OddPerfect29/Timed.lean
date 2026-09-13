import BBRank.OddPerfect29.Macros

/-! Exact-time symbolic execution, used to certify the linear copy-free reset cost. -/

namespace BBRank.OddPerfect29
open Turing Multi
open M29 (machine)

def Runs (t : ℕ) (c c' : Multi.Cfg 29 2) : Prop := steps machine t (some c) = some c'

theorem Runs.refl (c : Multi.Cfg 29 2) : Runs 0 c c := rfl

theorem Runs.trans {t u : ℕ} {a b c : Multi.Cfg 29 2} (h : Runs t a b) (h' : Runs u b c) :
    Runs (u + t) a c := by unfold Runs at *; rw [steps_add, h, h']

theorem Runs.goes {t : ℕ} {a b : Multi.Cfg 29 2} (h : Runs t a b) : Goes a b := ⟨t, h⟩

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

macro "rtime29" q:num w:num : tactic =>
  `(tactic| (apply Runs.trans (t := 1); · apply runR (q' := $q) (w := $w); row29))
macro "ltime29" q:num w:num : tactic =>
  `(tactic| (apply Runs.trans (t := 1); · apply runL (q' := $q) (w := $w); row29))

attribute [irreducible] Runs

end BBRank.OddPerfect29
