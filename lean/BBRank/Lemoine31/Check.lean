import BBRank.Lemoine31.Halts

/-! Compile-time inspection of the principal symbolic results and their trust dependencies. -/

#check BBRank.Lemoine31.pointer_run
#check BBRank.Lemoine31.prime_run_g1
#check BBRank.Lemoine31.composite_run_g1
#check BBRank.Lemoine31.next_run
#check BBRank.Lemoine31.advance
#check BBRank.Lemoine31.search_found
#check BBRank.Lemoine31.search_fail
#check BBRank.Lemoine31.boot_steps
#check BBRank.Lemoine31.round_good
#check BBRank.Lemoine31.round_bad
#check BBRank.Lemoine31.halts_iff_not_lemoine
#print axioms BBRank.Lemoine.conjecture_iff_good
#print axioms BBRank.Lemoine31.prime_run
#print axioms BBRank.Lemoine31.composite_run
#print axioms BBRank.Lemoine31.boot_steps
#print axioms BBRank.Lemoine31.halts_iff_not_lemoine
#print axioms BBRank.Lemoine31.nonhalts_iff_lemoine
