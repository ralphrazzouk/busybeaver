import BBRank.OddPerfect34.Halts

/-! Compile-time inspection of the fixed-span proof's key contracts and trust dependencies. -/

#check BBRank.OddPerfect34.pointer_run
#check BBRank.OddPerfect34.sub_sweep
#check BBRank.OddPerfect34.trial_step
#check BBRank.OddPerfect34.phase_loop
#check BBRank.OddPerfect34.copy_run
#check BBRank.OddPerfect34.copy_finish
#check BBRank.OddPerfect34.final_next
#check BBRank.OddPerfect34.boot_steps
#check BBRank.OddPerfect34.boot
#check BBRank.OddPerfect34.criterion_iff_perfect
#check BBRank.OddPerfect34.small_odd_not_perfect
#check BBRank.OddPerfect34.halts_iff_exists_odd_natPerfect
#print axioms BBRank.OddPerfect34.trial_step
#print axioms BBRank.OddPerfect34.final_next
#print axioms BBRank.OddPerfect34.boot
#print axioms BBRank.OddPerfect34.halts_iff_exists_odd_natPerfect
#print axioms BBRank.OddPerfect34.nonhalts_iff_no_odd_natPerfect
