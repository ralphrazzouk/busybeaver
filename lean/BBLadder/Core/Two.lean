/-
Adapted from Leng Yijun's goldbach_tm (Apache-2.0), using mathlib's Turing.Tape. Modified by Joseph Jabbour and Ralph Razzouk for this repository: finite state types, blank-tape execution, and halting monotonicity. Retain the upstream terms and attribution in THIRD_PARTY_NOTICES.md and licenses/Apache-2.0.txt.
-/

import Mathlib.Computability.TuringMachine
import Mathlib.Tactic

/-!
# Two-symbol Turing machines

Two-symbol, one-tape Turing machines with `n` states, in the style of
`resources/goldbach_tm` (which in turn follows `Mathlib.Computability.TuringMachine`).
The machine starts in state `0` on the blank tape; a transition `none` is
undefined and halts the machine. This is the bbchallenge convention, so the
state count `n` is the one that appears on the Busy Beaver ladder.
-/

inductive Γ
  | zero
  | one
  deriving DecidableEq, Repr

instance : Inhabited Γ := ⟨Γ.zero⟩

instance : ToString Γ where
  toString
    | Γ.zero => "0"
    | Γ.one => "1"

/-- One transition: the direction to move and the symbol to write. -/
structure Stmt where
  move : Turing.Dir
  write : Γ

/-- An `n`-state machine. `none` means the transition is undefined (halt). -/
def Machine (n : ℕ) := Fin n → Γ → Option (Fin n × Stmt)

/-- A configuration: current state and tape. -/
structure Cfg (n : ℕ) where
  q : Fin n
  Tape : Turing.Tape Γ

/-- The initial configuration: state `0`, blank tape. -/
def init (n : ℕ) (h : 0 < n) : Cfg n := ⟨⟨0, h⟩, Turing.Tape.mk₁ []⟩

/-- One step of execution. `none` if the machine halts. -/
def step {n : ℕ} (M : Machine n) : Cfg n → Option (Cfg n) :=
  fun ⟨q, T⟩ ↦ (M q T.1).map fun ⟨q', a⟩ ↦ ⟨q', (T.write a.write).move a.move⟩

/-- The configuration after `i` steps, or `none` once the machine has halted. -/
def nth_cfg {n : ℕ} (M : Machine n) (h : 0 < n) : ℕ → Option (Cfg n)
  | 0 => some (init n h)
  | i + 1 => match nth_cfg M h i with
    | none => none
    | some cfg => step M cfg

/-- The machine halts (from the blank tape). -/
def Halts {n : ℕ} (M : Machine n) (h : 0 < n) : Prop := ∃ i, nth_cfg M h i = none

theorem nth_cfg_none_mono {n : ℕ} (M : Machine n) (h : 0 < n) {i j : ℕ} (hij : i ≤ j)
    (hi : nth_cfg M h i = none) : nth_cfg M h j = none := by
  induction j with
  | zero => simpa [Nat.le_zero.mp hij] using hi
  | succ j ih =>
    rcases Nat.lt_or_ge j i with hj | hj
    · have : i = j + 1 := by omega
      simpa [this] using hi
    · simp [nth_cfg, ih hj]
