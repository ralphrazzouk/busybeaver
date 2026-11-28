import BBRank.Quasiperfect30.Cattaneo

/-! Audit of the actual 30-state endpoint. The steady-state lemmas are those of the odd-perfect development with the capacity separated from the span; the finite table and boot certificates are kernel-checked (`decide!`), so `Lean.ofReduceBool` does not occur. -/

#check BBRank.Quasiperfect30.halt_iff
#check BBRank.Quasiperfect30.phase_loop
#check BBRank.Quasiperfect30.final_next
#check BBRank.Quasiperfect30.final_one
#check BBRank.Quasiperfect30.criterion_iff_quasiperfect
#check BBRank.Quasiperfect30.boot_steps
#check BBRank.Quasiperfect30.halts_iff_exists_odd_quasiperfect
#check BBRank.Quasiperfect30.quasiperfect_odd
#check BBRank.Quasiperfect30.halts_iff_exists_quasiperfect

example : Multi.Halts BBRank.Quasiperfect30.M30.machine (by decide : 0 < 30) ↔
    ∃ n : ℕ, Odd n ∧ BBRank.Quasiperfect30.Quasiperfect n := BBRank.Quasiperfect30.halts_iff_exists_odd_quasiperfect

/-- info: 'BBRank.Quasiperfect30.halts_iff_exists_odd_quasiperfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Quasiperfect30.halts_iff_exists_odd_quasiperfect

example : Multi.Halts BBRank.Quasiperfect30.M30.machine (by decide : 0 < 30) ↔
    ∃ n : ℕ, ∑ i ∈ n.divisors, i = 2 * n + 1 := BBRank.Quasiperfect30.halts_iff_exists_quasiperfect

/-- info: 'BBRank.Quasiperfect30.halts_iff_exists_quasiperfect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Quasiperfect30.halts_iff_exists_quasiperfect
