import BBLadder.Markov.Framework156

/-!
# Usability smoke test

Every top-level framework result applied at concrete arguments, with the conclusion left to be
inferred. The point is not the conclusions but the **hypotheses**: a theorem can compile and
still be unusable if some side condition can never be discharged, and `lake build` cannot tell
the difference. `dispatch_walk` shipped with exactly that defect — `∀ j, j < l.length`, which is
false for every finite list — and this file is what catches that class of mistake.
-/

namespace BBLadder.Markov.F156

open Multi Multi.Framework M156 Turing

/-- `SEL`: three registers before the selected one, gap 4. -/
def smoke_sel := sel_run [] 0 4 [3] 7 5 [2] (by omega)

/-- `INC`. -/
def smoke_inc := inc_run [] 0 4 [3] 7 [2] (by simp) (by omega)

/-- `DECNZ`, register zero — the branch that breaks an extra level. -/
def smoke_decnz_zero := decnz_zero_run [] 0 0 4 [3] 6 [2] (by simp) (by omega)

/-- `DECNZ`, register non-zero. -/
def smoke_decnz_pos :=
  decnz_pos_run [] 0 4 [3] (by simp) 7 (by omega) [2] 2 (by omega) (by omega)

/-- Entering an instruction from the decision DAG. -/
def smoke_enter (q qop : Fin n) (hq : machine q 0 = some (qop, ⟨Dir.right, 0⟩)) :=
  enter_instruction machine q qop [1, 0] 4 [3, 7] 2 (by omega) hq

/-- The boot. -/
def smoke_boot := boot

/-- Dispatch, end to end: gap padding 6, head 3 cells into a pointer. -/
def smoke_dispatch (l : List (Fin 2)) (hlen : 6 + 3 < (List.replicate 6 (0 : Fin 2) ++ l).length)
    (hmark : l.getD 0 default = 1) (hl0 : 0 < l.length)
    (hsafe : ∀ s', s' ≤ 3 → dcount (List.replicate 6 (0 : Fin 2) ++ l) 0 (6 + 3) s' < 5) :=
  dispatch_full_run l 6 3 (by omega) hlen hmark hl0 hsafe

/-- One `SEL` cycle applies — pointer `[1, 0]`, gap 5, padding 6. -/
def smoke_cycle_sel (q : Fin n) (hpath : DagPath machine dag0 [1, 0])
    (hwalk : dagWalk machine dag0 [1, 0] = some q)
    (hq : machine q 0 = some (sel, ⟨Dir.right, 0⟩))
    (hsafe : ∀ s', s' ≤ 2 →
      dcount (List.replicate 6 (0 : Fin 2) ++ tape [1, 0, 1] 4 ([3] ++ 7 :: 5 :: [2]) 1)
        0 (6 + 2) s' < 5) :=
  cycle_sel [1, 0] 5 [3] 7 5 [2] q 6 (by omega) (by omega) hpath hwalk hq hsafe

/-- One `INC` cycle applies. -/
def smoke_cycle_inc (hpath : DagPath machine dag0 (descend [1] ++ List.replicate 1 1))
    (hwalk : dagWalk machine dag0 (descend [1] ++ List.replicate 1 1) = some inc)
    (hsafe : ∀ s', s' ≤ 1 →
      dcount (List.replicate 6 (0 : Fin 2) ++ tape [1, 1] (4 + 1) ([3] ++ (7 + 1) :: [2])
        ([3] ++ (7 + 1) :: [2]).length) 0 (6 + 1) s' < 5) :=
  cycle_inc [1] 1 4 [3] (by simp) 7 [2] 6 (by omega) (by omega) hpath hwalk hsafe

/-- One successful `DECNZ` cycle applies. -/
def smoke_cycle_decnz_pos (hpath : DagPath machine dag0 (descend [1] ++ List.replicate 1 1))
    (hwalk : dagWalk machine dag0 (descend [1] ++ List.replicate 1 1) = some dec)
    (hsafe : ∀ s', s' ≤ 1 →
      dcount (List.replicate 6 (0 : Fin 2) ++ tape [1, 1] (4 + 1 + 1) ([3] ++ (7 - 1) :: [2])
        ([3] ++ (7 - 1) :: [2]).length) 0 (6 + 1) s' < 5) :=
  cycle_decnz_pos [1] 1 4 [3] (by simp) 7 (by omega) [2] 6 (by omega) (by omega)
    hpath hwalk hsafe

/-- One failing `DECNZ` cycle applies. -/
def smoke_cycle_decnz_zero
    (hpath : DagPath machine dag0 (descend (descend [1] ++ List.replicate 1 1) ++ List.replicate 0 1))
    (hwalk : dagWalk machine dag0 (descend (descend [1] ++ List.replicate 1 1) ++ List.replicate 0 1)
      = some dec)
    (hsafe : ∀ s', s' ≤ 1 →
      dcount (List.replicate 6 (0 : Fin 2) ++ tape [1, 1] (4 + 1 + 0 + 1 + 1) (([3] ++ [6]) ++ 0 :: [2])
        (([3] ++ [6]) ++ 0 :: [2]).length) 0 (6 + 1) s' < 5) :=
  cycle_decnz_zero [1] 1 0 4 [3] 6 [2] (by simp) 6 (by omega) (by omega) hpath hwalk hsafe

/-- One back-edge cycle applies. -/
def smoke_cycle_continue (q : Fin n) (hpath : DagPath machine dag0 ([1, 0] ++ [1]))
    (hwalk : dagWalk machine dag0 ([1, 0] ++ [1]) = some q)
    (hq : machine q 1 = some (cont1, ⟨Dir.left, 0⟩)) (hsafe : IPSafe [1, 0]) :=
  cycle_continue [1, 0] 4 [3, 7] 2 q 6 (by omega) (by omega) (by simp) hpath hwalk hq hsafe

/-- The five-level exit applies. -/
def smoke_cycle_break4 (q : Fin n) (hpath : DagPath machine dag0 (levels [1] [0, 0, 0, 0, 0]))
    (hwalk : dagWalk machine dag0 (levels [1] [0, 0, 0, 0, 0]) = some q)
    (hq : machine q 1 = some (brk4, ⟨Dir.left, 0⟩)) :=
  cycle_break4 [1] [0, 0, 0, 0, 0] rfl 4 [3, 7] 2 q 6 (by omega) (by omega) hpath hwalk hq
    (by decide)

end BBLadder.Markov.F156
