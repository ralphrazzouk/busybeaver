import BBRank.Brocard51.Main

/-! Dependency audit for the completed concrete-machine equivalence. The finite table certificate is kernel-checked with `decide!`, so `Lean.ofReduceBool` does not occur; none of the unbounded execution proofs uses evaluation at all. -/

namespace BBRank.Brocard51

#check halts_iff_not_brocard
#print axioms table_eq
#print axioms boot
#print axioms recover_Q
#print axioms inner_zero
#print axioms inner_one
#print axioms underflow
#print axioms guard_small
#print axioms guard_eight
#print axioms exact_reject
#print axioms exact_halt
#print axioms multiply
#print axioms test_result
#print axioms round_result
#print axioms factorial_round
#print axioms square_below_eight
#print axioms round_ne
#print axioms represented
#print axioms halts_iff_not_brocard

end BBRank.Brocard51
