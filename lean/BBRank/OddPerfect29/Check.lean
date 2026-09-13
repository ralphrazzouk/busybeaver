import BBRank.OddPerfect29.Halts

/-! Audit the actual 29-state endpoint, including the odd-only modulus-one case, capacity-marker framing, and exact reset runtime. Native reduction is confined to finite table and boot certificates. -/

#check BBRank.OddPerfect29.halt_iff
#check BBRank.OddPerfect29.pointer_wrap_one
#check BBRank.OddPerfect29.finish_zero
#check BBRank.OddPerfect29.sub_hole_zero
#check BBRank.OddPerfect29.sub_hole_sweep
#check BBRank.OddPerfect29.sub_hole_run
#check BBRank.OddPerfect29.trial_step
#check BBRank.OddPerfect29.reset_run
#check BBRank.OddPerfect29.criterion_iff_perfect
#check BBRank.OddPerfect29.boot_rejected
#check BBRank.OddPerfect29.boot_steps
#check BBRank.OddPerfect29.halts_iff_exists_odd_natPerfect
#check BBRank.OddPerfect29.nonhalts_iff_no_odd_natPerfect
#print axioms BBRank.OddPerfect29.pointer_wrap_one
#print axioms BBRank.OddPerfect29.finish_zero
#print axioms BBRank.OddPerfect29.sub_hole_zero
#print axioms BBRank.OddPerfect29.sub_hole_sweep
#print axioms BBRank.OddPerfect29.trial_step
#print axioms BBRank.OddPerfect29.reset_run
#print axioms BBRank.OddPerfect29.boot_steps

example : Multi.Halts BBRank.OddPerfect29.M29.machine (by decide : 0 < 29) ↔
    ∃ n : ℕ, Odd n ∧ Nat.Perfect n := BBRank.OddPerfect29.halts_iff_exists_odd_natPerfect

/-- info: 'BBRank.OddPerfect29.halts_iff_exists_odd_natPerfect' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddPerfect29.halts_iff_exists_odd_natPerfect
