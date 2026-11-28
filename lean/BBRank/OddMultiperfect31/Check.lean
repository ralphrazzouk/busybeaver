import BBRank.OddMultiperfect31.Halts

/-! Audit of the actual 31-state endpoint. The divisor-ring lemmas are the odd-perfect development's on the same state indices; the wrap-around subtraction, its modular arithmetic, the judge and the boot are new. The finite table and boot certificates are kernel-checked (`decide!`), so `Lean.ofReduceBool` does not occur. -/

#check BBRank.OddMultiperfect31.sub_hole_wrap
#check BBRank.OddMultiperfect31.trial_step
#check BBRank.OddMultiperfect31.phase_loop
#check BBRank.OddMultiperfect31.wsub_full_eq_zero_iff
#check BBRank.OddMultiperfect31.final_next
#check BBRank.OddMultiperfect31.final_zero
#check BBRank.OddMultiperfect31.boot_steps
#check BBRank.OddMultiperfect31.halts_iff_exists_odd_multiperfect

example : Multi.Halts BBRank.OddMultiperfect31.M31.machine (by decide : 0 < 31) ↔
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ n ∣ ∑ i ∈ n.divisors, i :=
  BBRank.OddMultiperfect31.halts_iff_exists_odd_multiperfect

/-- info: 'BBRank.OddMultiperfect31.halts_iff_exists_odd_multiperfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.OddMultiperfect31.halts_iff_exists_odd_multiperfect
