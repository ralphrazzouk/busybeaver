import BBRank.WeakCollatz51.Halts

/-! Reproducible signature and axiom audit of the 51-state verification. `Lean.ofReduceBool` is used only by finite table and boot certificates; no `sorryAx` or user axioms are permitted. -/

namespace BBRank.WeakCollatz51

#check value_step
#check compare_ne
#check compare_equal
#check count_more
#check next_round
#check iteration_prefix
#check round_advance
#check boot
#check halts_iff_not_weakCollatz

#print axioms value_step
#print axioms compare_ne
#print axioms next_round
#print axioms boot
#print axioms halts_iff_not_weakCollatz

end BBRank.WeakCollatz51
