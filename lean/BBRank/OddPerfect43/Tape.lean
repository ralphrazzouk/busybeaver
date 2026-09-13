import BBRank.OddPerfect43.Macros

/-! Blank-padding equalities for the infinite tape; these do not discard nonblank work cells. -/

namespace BBRank.OddPerfect43

open Turing Multi

@[simp] theorem blank_replicate (z : ℕ) :
    ListBlank.mk (List.replicate z (0 : Bit)) = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨z, rfl⟩)

@[simp] theorem blank_zero_cons :
    (ListBlank.mk ([] : List Bit)).cons 0 = ListBlank.mk [] :=
  blank_replicate 1

theorem cfg_congr {L L' R R' : List Bit} (q : State)
    (hL : ListBlank.mk L = ListBlank.mk L') (hR : ListBlank.mk R = ListBlank.mk R') :
    cfg q L R = cfg q L' R' := by simp only [cfg, Tape.mk₂, hL, hR]

theorem lcfg_congr_left {L L' : List Bit} (q : State) (R : List Bit)
    (h : ListBlank.mk L = ListBlank.mk L') : lcfg q L R = lcfg q L' R :=
  congrArg (fun b : ListBlank Bit => (⟨q, ⟨b.head, b.tail, ListBlank.mk R⟩⟩ : Multi.Cfg 43 2)) h

@[simp] theorem blank_append_nil (l : List Bit) :
    ListBlank.append l (ListBlank.mk []) = ListBlank.mk l := by
  rw [ListBlank.append_mk, List.append_nil]

/-- Normalize only genuine infinite blank tails. -/
macro "blank_tape" : tactic => `(tactic|
  (simp only [cfg, Tape.mk₂, ones, List.replicate_succ, List.replicate_zero,
    ← ListBlank.append_mk, ← ListBlank.cons_mk, blank_replicate, blank_zero_cons,
    ListBlank.append, blank_append_nil]; try rfl))

end BBRank.OddPerfect43
