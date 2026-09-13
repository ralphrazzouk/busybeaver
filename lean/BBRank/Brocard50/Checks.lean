import BBRank.Brocard50.Boot
import BBRank.Brocard50.Overshoot
import BBRank.Brocard50.EarlyRounds

/-! Small interface facts and an explicit dependency audit for the symbolic results. This module deliberately does not assert a Brocard halting equivalence. -/

namespace BBRank.Brocard50

open Multi Turing
open M50 (machine)

/-- C8 on 1 is the only undefined transition in the actual table. -/
theorem undefined_iff (q : Fin 50) (s : Fin 2) :
    machine q s = none ↔ q = 26 ∧ s = 1 := by
  rw [table_eq]
  have h : ∀ q s, decoded q s = none ↔ q = 26 ∧ s = 1 := by decide
  exact h q s

/-- This characterizes a halting *step*, not reachability of that step from blank tape. -/
theorem step_none_iff (c : Multi.Cfg 50 2) :
    Multi.step machine c = none ↔ c.q = 26 ∧ c.Tape.head = 1 := by
  cases c
  simp [Multi.step, undefined_iff]

#print axioms boot
#print axioms square_holes
#print axioms square_passes
#print axioms multiply
#print axioms inner_overshoot
#print axioms sixth_round_bad_multiply
#print axioms sixth_round_bad_reset
#print axioms step_none_iff
#print axioms blank_reaches_sixth
#print axioms blank_reaches_bad_multiply
#print axioms blank_reaches_bad_reset

end BBRank.Brocard50
