import BBRank.OddPerfect30.Halts

/-! Audit the actual 30-state endpoint, including the odd-only modulus-one case, capacity-marker framing, and exact reset runtime. Native reduction is confined to finite table and boot certificates. -/

#check BBRank.OddPerfect30.pointer_wrap_one
#check BBRank.OddPerfect30.trial_step
#check BBRank.OddPerfect30.reset_run
#check BBRank.OddPerfect30.criterion_iff_perfect
#check BBRank.OddPerfect30.boot_steps
#check BBRank.OddPerfect30.halts_iff_exists_odd_natPerfect
#print axioms BBRank.OddPerfect30.pointer_wrap_one
#print axioms BBRank.OddPerfect30.trial_step
#print axioms BBRank.OddPerfect30.reset_run
#print axioms BBRank.OddPerfect30.boot_steps

/-- info: 'BBRank.OddPerfect30.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect30.halts_iff_exists_odd_natPerfect
