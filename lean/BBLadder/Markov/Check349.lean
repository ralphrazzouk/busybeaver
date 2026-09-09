import BBLadder.Markov.Conjecture
import BBLadder.Markov.Machine349

/-!
# Evaluation checks

Cross-checks between the Lean definition of the machine and the Python
simulator `src/bb/nqltm.py`. `runFor` steps the machine `k` times and reports
the state reached; the same numbers from Python are recorded alongside.
(Executables cannot be linked against Mathlib on this Windows setup — leanc hits
the command-line length limit — so this is done with `#eval`.)
-/

namespace BBLadder.Markov

/-- Run `k` steps; return `(halted?, steps done, final state)`. -/
def runFor {n : ℕ} (M : Machine n) (h : 0 < n) (k : ℕ) : Bool × ℕ × ℕ :=
  let rec go (c : Cfg n) (i : ℕ) (fuel : ℕ) : Bool × ℕ × ℕ :=
    match fuel with
    | 0 => (false, i, c.q.val)
    | fuel + 1 =>
      match step M c with
      | none => (true, i, c.q.val)
      | some c' => go c' (i + 1) fuel
  go (init n h) 0 k

-- Python (`nqltm.py`, markov.tm): state after 1000 steps and 100000 steps.
#eval runFor M349.machine (by decide) 1000
#eval runFor M349.machine (by decide) 100000

end BBLadder.Markov
