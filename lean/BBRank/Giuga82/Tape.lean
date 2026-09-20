import BBRank.Giuga82.Macros

/-! Equalities for genuine infinite blank tails, with no finite tape cutoff. -/

namespace BBRank.Giuga82
open Turing Multi

@[simp] theorem blank_replicate (z : ℕ) :
    ListBlank.mk (List.replicate z (0 : Bit)) = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨z, rfl⟩)
@[simp] theorem blank_zero_cons :
    (ListBlank.mk ([] : List Bit)).cons 0 = ListBlank.mk [] := blank_replicate 1
@[simp] theorem blank_append_nil (l : List Bit) :
    ListBlank.append l (ListBlank.mk []) = ListBlank.mk l := by
  rw [ListBlank.append_mk, List.append_nil]

macro "blank82" : tactic => `(tactic|
  (simp only [cfg, Tape.mk₂, ones, zeros, List.replicate_succ, List.replicate_zero, List.cons_append, List.tail_cons, List.append_nil,
    ← ListBlank.append_mk, ← ListBlank.cons_mk, blank_replicate, blank_zero_cons,
    ListBlank.append, blank_append_nil]; try rfl))

end BBRank.Giuga82
