import Mathlib.Computability.TuringMachine
import Mathlib.Tactic

/-!
# Multi-symbol Turing machines

The same model as `BBLadder.Core.Two`, but over an alphabet `Fin k` with blank `0`.
Used for the hand-assembled machine (`Machine73.lean`, 73 states, 11 symbols).
-/

namespace Multi

/-- One transition: direction to move and symbol to write. -/
structure Stmt (k : ℕ) where
  move : Turing.Dir
  write : Fin k
  deriving DecidableEq

/-- An `n`-state machine over `k` symbols. `none` is an undefined transition (halt). -/
def Machine (n k : ℕ) := Fin n → Fin k → Option (Fin n × Stmt k)

structure Cfg (n k : ℕ) [Inhabited (Fin k)] where
  q : Fin n
  Tape : Turing.Tape (Fin k)

variable {n k : ℕ} [Inhabited (Fin k)]

def step (M : Machine n k) : Cfg n k → Option (Cfg n k) :=
  fun ⟨q, T⟩ ↦ (M q T.1).map fun ⟨q', a⟩ ↦ ⟨q', (T.write a.write).move a.move⟩

def init (hn : 0 < n) : Cfg n k :=
  ⟨⟨0, hn⟩, Turing.Tape.mk₁ []⟩

def nth_cfg (M : Machine n k) (hn : 0 < n) : ℕ → Option (Cfg n k)
  | 0 => some (init hn)
  | i + 1 => match nth_cfg M hn i with
    | none => none
    | some cfg => step M cfg

def Halts (M : Machine n k) (hn : 0 < n) : Prop := ∃ i, nth_cfg M hn i = none

/-- Parse `<write><L|R><target>` or `-`. -/
def parseEntry (k : ℕ) (s : String) : Option (ℕ × Stmt k) :=
  if s = "-" then none else
  let digits := s.takeWhile Char.isDigit
  let rest := s.drop digits.length
  match digits.toNat?, (rest.drop 1).toNat? with
  | some w, some t =>
    if hw : w < k then
      some (t, ⟨if rest.get 0 = 'R' then Turing.Dir.right else Turing.Dir.left, ⟨w, hw⟩⟩)
    else none
  | _, _ => none

/-- Build a machine from a flat table with raw `ℕ` targets (row-major: `k*q + s`). -/
def ofTable (n k : ℕ) (table : Array (Option (ℕ × Stmt k))) : Machine n k := fun q s =>
  match table.getD (k * q.val + s.val) none with
  | none => none
  | some (t, st) => if h : t < n then some (⟨t, h⟩, st) else none

end Multi
