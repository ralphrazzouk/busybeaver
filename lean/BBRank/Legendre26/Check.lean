import BBRank.Legendre26.Halts

/-! Compile-time inspection of the principal symbolic results and their trust dependencies. -/

#check BBRank.Legendre26.pointer_run
#check BBRank.Legendre26.prime_run
#check BBRank.Legendre26.composite_run
#check BBRank.Legendre26.copy_run
#check BBRank.Legendre26.composite_next
#check BBRank.Legendre26.prime_next
#check BBRank.Legendre26.boot_steps
#check BBRank.Legendre26.interval_good
#check BBRank.Legendre26.interval_bad
#check BBRank.Legendre26.reaches_interval
#check BBRank.Legendre26.halts_iff_not_legendre
#print axioms BBRank.Legendre26.prime_run
#print axioms BBRank.Legendre26.composite_run
#print axioms BBRank.Legendre26.boot_steps
#print axioms BBRank.Legendre26.halts_iff_not_legendre
#print axioms BBRank.Legendre26.nonhalts_iff_legendre
