import BBRank.Zaremba76.ContinuedFraction

/-! Reproducible axiom audit for the Zaremba76 development. Expected on every line: `propext`, `Classical.choice`, and `Quot.sound`; the table certificates and the 20-step boot are kernel-checked with `decide!`, so `Lean.ofReduceBool` does not occur. -/

#print axioms BBRank.Zaremba76.M76.table_size
#print axioms BBRank.Zaremba76.M76.table_wf
#print axioms BBRank.Zaremba76.M76.stateNames_size
#print axioms BBRank.Zaremba76.boot_steps
#print axioms BBRank.Zaremba76.boot_first_copy
#print axioms BBRank.Zaremba76.copy_all
#print axioms BBRank.Zaremba76.left_full
#print axioms BBRank.Zaremba76.right_full
#print axioms BBRank.Zaremba76.reset_left
#print axioms BBRank.Zaremba76.reset_right
#print axioms BBRank.Zaremba76.quota_fail
#print axioms BBRank.Zaremba76.next_halt
#print axioms BBRank.Zaremba76.phaseOk_iff_aux
#print axioms BBRank.Zaremba76.ok_iff_euclidOk
#print axioms BBRank.Zaremba76.phase_decides
#print axioms BBRank.Zaremba76.scan_accept
#print axioms BBRank.Zaremba76.scan_halt
#print axioms BBRank.Zaremba76.candidate_next
#print axioms BBRank.Zaremba76.candidate_halt
#print axioms BBRank.Zaremba76.reaches_candidate
#print axioms BBRank.Zaremba76.halts_iff
#print axioms BBRank.Zaremba76.halts_iff_not_zaremba
#print axioms BBRank.Zaremba76.nonhalts_iff_zaremba
#print axioms BBRank.Zaremba76.euclidOk_iff_gcd_cf
#print axioms BBRank.Zaremba76.zarembaBound5_iff_cf
#print axioms BBRank.Zaremba76.halts_iff_not_zarembaCF
