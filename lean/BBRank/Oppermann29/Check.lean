import BBRank.Oppermann29.Halts

/-! Compile-time inspection of the principal symbolic results and their trust dependencies. -/

#check BBRank.Oppermann29.pointer_run
#check BBRank.Oppermann29.prime_run
#check BBRank.Oppermann29.composite_run
#check BBRank.Oppermann29.copy_run
#check BBRank.Oppermann29.composite_next
#check BBRank.Oppermann29.prime_next
#check BBRank.Oppermann29.boot_steps
#check BBRank.Oppermann29.interval_good
#check BBRank.Oppermann29.interval_bad
#check BBRank.Oppermann29.reaches_interval
#check BBRank.Oppermann29.halts_iff_not_oppermann
#print axioms BBRank.Oppermann.conjecture_iff_good
#print axioms BBRank.Oppermann29.prime_run
#print axioms BBRank.Oppermann29.composite_run
#print axioms BBRank.Oppermann29.boot_steps
#print axioms BBRank.Oppermann29.halts_iff_not_oppermann
#print axioms BBRank.Oppermann29.nonhalts_iff_oppermann
