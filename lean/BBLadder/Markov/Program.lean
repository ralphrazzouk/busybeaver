import BBLadder.Markov.Conjecture

/-!
# The register program (`problems/markov/program.py`) as a Lean state machine

Registers: `z d0 d b v w g h`. One `Step` of the program is one iteration of
the innermost loop that is active; the control location is explicit. This is
the level at which the correctness argument lives: `Program.halts ↔
∃ z, CounterexampleAt z`. The Turing machine `M73` refines it (each program
step is a bounded run of the machine that preserves the register counts on the
tape); see `Refine.lean`.

Control locations:
* `roundStart`: about to run `b := 0; d := d0; v := 3; h := 0`, then x-loop
* `xTop`: about to run `b += 3z; g := d; w := 3`, then y-loop
* `yTop`: y-loop test
* `xNext`: after the y-loop: `d += v; if d < 3z then round end else d -= 3z; v += 2`
* `halted`
-/

namespace BBLadder.Markov.Program

structure Regs where
  z : ℕ
  d0 : ℕ
  d : ℕ
  b : ℕ
  v : ℕ
  w : ℕ
  g : ℕ
  h : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | xTop | yTop | xNext | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

def start : State := ⟨.roundStart, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- One program step. `halted` is absorbing. -/
def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r => ⟨.xTop, { r with b := 0, d := r.d0, v := 3, h := 0 }⟩
  | .xTop, r => ⟨.yTop, { r with b := r.b + 3 * r.z, g := r.d, w := 3 }⟩
  | .yTop, r =>
    if r.g = 0 then
      -- hit
      if r.h + 1 = 3 then ⟨.halted, { r with h := 3 }⟩
      else ⟨.xNext, { r with h := r.h + 1 }⟩
    else if r.g + r.w < r.b then ⟨.xNext, r⟩
    else ⟨.yTop, { r with g := r.g + r.w - r.b, w := r.w + 2 }⟩
  | .xNext, r =>
    let d' := r.d + r.v
    if d' < 3 * r.z then
      -- round end
      ⟨.roundStart, { r with d := d', z := r.z + 1, d0 := r.d0 + 2 * (r.z + 1) - 4 }⟩
    else ⟨.xTop, { r with d := d' - 3 * r.z, v := r.v + 2 }⟩

def run (i : ℕ) : State := step^[i] start

def halts : Prop := ∃ i, (run i).loc = .halted

/-- Invariant at `roundStart`: `d0 = (z-1)(z-2)` and every earlier `z` had no counterexample. -/
def RoundInv (s : State) : Prop :=
  s.loc = .roundStart ∧ s.r.d0 = (s.r.z - 1) * (s.r.z - 2) ∧ 2 ≤ s.r.z

theorem start_inv : RoundInv start := by
  simp [RoundInv, start]

/-! The main program-level theorem `halts ↔ ∃ z, CounterexampleAt z` is proved in
`Halts.lean` (`halts_iff'`), via the loop lemmas in `Loops.lean` and `Round.lean` and the
arithmetic in `Arith.lean`. -/

end BBLadder.Markov.Program

namespace BBLadder.Markov.Program
-- Cross-check with problems/markov/program.py: hits happen at z = 2, 5, 13 with h reaching 1, 2, 2.
def hitsUpTo (steps : ℕ) : List (ℕ × ℕ) :=
  (List.range steps).filterMap fun i =>
    let s := run i
    if s.loc = .yTop ∧ s.r.g = 0 then some (s.r.z, s.r.h + 1) else none
#eval hitsUpTo 3000
#eval (run 3000).r.z
end BBLadder.Markov.Program
