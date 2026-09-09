import BBLadder.Markov.Conjecture
import BBLadder.Markov.Machine349

/-!
# Main statement

The compiled 349-state machine `BBLadder.Markov.M349.machine` halts from the blank
tape if and only if the Markov uniqueness conjecture is false.

This is the theorem that turns the machine into a rung of the Busy Beaver
ladder: `n_ZF(Markov uniqueness) ≤ 349`. For a compiled machine the proof
amounts to verifying the NQL compiler's register-machine encoding, which is not
attempted here; the theorem is stated with `sorry` as the specification the
hand-built machine must eventually satisfy, at which point `M349` is replaced by
that machine and the proof follows the structure of `goldbach_tm`:

1. an invariant describing the tape at the top of each `z` iteration,
2. a lemma that one `z` iteration transforms the invariant for `z` into the
   invariant for `z + 1` when `markovPairs z` has at most one element,
3. a lemma that the iteration halts when `markovPairs z` has two elements,
4. induction over `z` for the never-halts direction, `Nat.find` for the
   halts direction.
-/

namespace BBLadder.Markov

open M349

theorem n_pos : 0 < M349.n := by decide

/-- The machine halts iff the uniqueness conjecture is false. -/
theorem halts_iff_counterexample :
    Halts machine n_pos ↔ ∃ z, CounterexampleAt z := by
  sorry

theorem halts_iff_not_uniqueness :
    Halts machine n_pos ↔ ¬ MarkovUniqueness := by
  rw [halts_iff_counterexample, markovUniqueness_iff]
  push_neg
  rfl

end BBLadder.Markov
