import BBRank.Lemoine29.Halts

/-! Compile-time inspection of the principal symbolic results and their trust dependencies. -/

#check BBRank.Lemoine29.pointer_run
#check BBRank.Lemoine29.prime_run_g1
#check BBRank.Lemoine29.composite_run_g1
#check BBRank.Lemoine29.unfail_run
#check BBRank.Lemoine29.advance
#check BBRank.Lemoine29.search_found
#check BBRank.Lemoine29.search_fail
#check BBRank.Lemoine29.boot_steps
#check BBRank.Lemoine29.round_good
#check BBRank.Lemoine29.round_bad
#check BBRank.Lemoine29.halts_iff_not_lemoine
#print axioms BBRank.Lemoine.conjecture_iff_good
#print axioms BBRank.Lemoine29.prime_run
#print axioms BBRank.Lemoine29.composite_run
#print axioms BBRank.Lemoine29.boot_steps
#print axioms BBRank.Lemoine29.halts_iff_not_lemoine
#print axioms BBRank.Lemoine29.nonhalts_iff_lemoine
