import BBRank.AlmostPerfect30.Halts

/-! Audit of the actual 30-state endpoint. The steady-state lemmas are those of the odd-perfect development with the capacity separated from the span; the finite table and boot certificates are kernel-checked (`decide!`), so `Lean.ofReduceBool` does not occur. -/

#check BBRank.AlmostPerfect30.halt_iff
#check BBRank.AlmostPerfect30.phase_loop
#check BBRank.AlmostPerfect30.final_next
#check BBRank.AlmostPerfect30.final_one
#check BBRank.AlmostPerfect30.criterion_iff_almostPerfect
#check BBRank.AlmostPerfect30.boot_steps
#check BBRank.AlmostPerfect30.halts_iff_exists_odd_almostPerfect

example : Multi.Halts BBRank.AlmostPerfect30.M30.machine (by decide : 0 < 30) ↔
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ BBRank.AlmostPerfect30.AlmostPerfect n := BBRank.AlmostPerfect30.halts_iff_exists_odd_almostPerfect

/-- info: 'BBRank.AlmostPerfect30.halts_iff_exists_odd_almostPerfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.AlmostPerfect30.halts_iff_exists_odd_almostPerfect
