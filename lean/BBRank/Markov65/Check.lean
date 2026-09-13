import BBRank.Markov65.Halts

/-! Standalone integration and trust-boundary checks for the full machine theorem. -/

#check BBRank.Markov65.halts_iff_not_markovUniqueness
/-- info: 'BBRank.Markov65.halts_iff_not_markovUniqueness' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BBRank.Markov65.halts_iff_not_markovUniqueness
#print axioms BBRank.Markov65.positive_candidate
#print axioms BBRank.Markov65.unique_round_progress
#print axioms BBRank.Markov65.startup_candidate

example : Multi.Halts BBRank.Markov65.M65.machine (by decide : 0 < 65) ↔ ¬ MarkovUniqueness :=
  BBRank.Markov65.halts_iff_not_markovUniqueness
