import BBRank.Legendre29.Halts

/-! Compile-time inspection of the principal symbolic results and their trust dependencies. -/

#check BBRank.Legendre29.pointer_run
#check BBRank.Legendre29.prime_run
#check BBRank.Legendre29.composite_run
#check BBRank.Legendre29.copy_run
#check BBRank.Legendre29.composite_next
#check BBRank.Legendre29.prime_next
#check BBRank.Legendre29.boot_steps
#check BBRank.Legendre29.interval_good
#check BBRank.Legendre29.interval_bad
#check BBRank.Legendre29.reaches_interval
#check BBRank.Legendre29.halts_iff_not_legendre
#print axioms BBRank.Legendre29.prime_run
#print axioms BBRank.Legendre29.composite_run
#print axioms BBRank.Legendre29.boot_steps
#print axioms BBRank.Legendre29.halts_iff_not_legendre
#print axioms BBRank.Legendre29.nonhalts_iff_legendre
