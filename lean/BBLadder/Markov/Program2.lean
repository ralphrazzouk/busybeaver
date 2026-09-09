import BBLadder.Markov.Program

/-!
# The shrink-only register program (`problems/markov/program2.py`)

The 2-symbol machine implements this variant of the Markov register program rather than
`Program.lean`'s. Where `Program` keeps `b = 3xz`, `v = 2x+1`, `w = 2y+1` and *grows* them, this
keeps `c = 3z − v` and `e = b − w` and *shrinks* them, so that every register touched inside a
loop is only ever decremented — which is what a `decnz`-only machine needs.

The two programs produce the same hits and halt at the same `z`; `program2.py` checks this to
`z = 400` and `Program2.lean` will prove it, by the change of variables

    c = 3z − v          e = b − w          e0 = b

The 156-state machine is built from this program by `markov_tme.py` (its ten registers are
`z d0 d c e0 g e hr f s`, with `hr` a hit *budget* counting down and `f`, `s` scratch), so it
is `Program2` — not `Program` — that the tape-level refinement targets.

Control locations mirror `program2.py`:
* `roundStart`: about to run `h := 0; c := 3z−3; d := d0; t := 3z; e0 := 0`, then x-loop
* `xTop`: about to run `e0 += t; g := d; e := e0 − 3`, then y-loop
* `yTop`: the y-loop test
* `xNext`: after the y-loop: `if d < c then round end else d −= c; c −= 2`
* `halted`
-/

namespace BBLadder.Markov.Program2

structure Regs where
  z : ℕ
  d0 : ℕ
  h : ℕ
  c : ℕ
  d : ℕ
  t : ℕ
  e0 : ℕ
  g : ℕ
  e : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | xTop | yTop | xNext | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

def start : State := ⟨.roundStart, ⟨2, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- One program step. `halted` is absorbing. -/
def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r =>
    ⟨.xTop, { r with h := 0, c := 3 * r.z - 3, d := r.d0, t := 3 * r.z, e0 := 0 }⟩
  | .xTop, r =>
    let e0' := r.e0 + r.t
    ⟨.yTop, { r with e0 := e0', g := r.d, e := e0' - 3 }⟩
  | .yTop, r =>
    if r.g = 0 then
      if r.h + 1 = 3 then ⟨.halted, { r with h := 3 }⟩
      else ⟨.xNext, { r with h := r.h + 1 }⟩
    else if r.g < r.e then ⟨.xNext, r⟩
    else ⟨.yTop, { r with g := r.g - r.e, e := r.e - 2 }⟩
  | .xNext, r =>
    if r.d < r.c then
      ⟨.roundStart, { r with z := r.z + 1, d0 := r.d0 + 2 * (r.z + 1) - 4 }⟩
    else ⟨.xTop, { r with d := r.d - r.c, c := r.c - 2 }⟩

def run (i : ℕ) : State := step^[i] start

def halts : Prop := ∃ i, (run i).loc = .halted

/-! ## Correspondence with `Program`

At matching control points the two register sets are related by

    c = 3z − v,   e = b − w,   e0 = b,   t = 3z,   h = h,   z = z,   d0 = d0,   d = d,   g = g

`Program` can only be in these states with `v ≤ 3z` and `w ≤ b`, which is what makes the
subtractions exact; that is the invariant `Program.lean` calls `RoundInv` extended to the inner
loops, and is proved alongside the correspondence.
-/

/-- The change of variables, as a relation between states at the same control location. -/
def Corr (p : Program.State) (q : State) : Prop :=
  (match p.loc, q.loc with
    | .roundStart, .roundStart => True
    | .xTop, .xTop => True
    | .yTop, .yTop => True
    | .xNext, .xNext => True
    | .halted, .halted => True
    | _, _ => False) ∧
  q.r.z = p.r.z ∧ q.r.d0 = p.r.d0 ∧
  (p.loc ≠ .roundStart → q.r.h = p.r.h ∧ q.r.d = p.r.d ∧ q.r.t = 3 * p.r.z) ∧
  (p.loc = .yTop ∨ p.loc = .xNext → q.r.g = p.r.g) ∧
  (p.loc = .xTop ∨ p.loc = .yTop ∨ p.loc = .xNext → q.r.c + p.r.v = 3 * p.r.z) ∧
  (p.loc = .xTop ∨ p.loc = .yTop ∨ p.loc = .xNext → q.r.e0 = p.r.b) ∧
  (p.loc = .yTop → q.r.e + p.r.w = p.r.b)

theorem corr_start : Corr Program.start start := by
  simp [Corr, Program.start, start]

/-- The bounds that make `Program2`'s subtractions exact, in `Program`'s terms. Two are
unconditional (`v ≤ 3z` in the x-loop, `w ≤ b` in the y-loop); two are conditional on the branch
the program is about to take, and are the facts `program2.py` asserts at run time: when the
y-loop subtracts, `w + 2 ≤ b` (so `e ≥ 2`); when the x-loop continues, `v + 2 ≤ 3z` (so
`c ≥ 2`). `Loops.lean`'s `YInv` and `Round.lean`'s `XInv` supply all four. -/
def Bounds (p : Program.State) : Prop :=
  2 ≤ p.r.z ∧
  (p.loc = .xTop ∨ p.loc = .yTop ∨ p.loc = .xNext → p.r.v ≤ 3 * p.r.z) ∧
  (p.loc = .yTop ∨ p.loc = .xNext → 3 ≤ p.r.b) ∧
  (p.loc = .yTop → p.r.w ≤ p.r.b) ∧
  (p.loc = .yTop → p.r.g ≠ 0 → p.r.b ≤ p.r.g + p.r.w → p.r.w + 2 ≤ p.r.b) ∧
  (p.loc = .xNext → 3 * p.r.z ≤ p.r.d + p.r.v → p.r.v + 2 ≤ 3 * p.r.z)

/-- **One step each, in lockstep.** `Program` and `Program2` have the same control graph, and
under the change of variables their steps agree location by location. -/
theorem corr_step (p : Program.State) (q : State) (hc : Corr p q) (hb : Bounds p) :
    Corr (Program.step p) (step q) := by
  obtain ⟨pl, pr⟩ := p
  obtain ⟨ql, qr⟩ := q
  simp only [Corr, Bounds] at hc hb
  obtain ⟨hloc, hz, hd0, hnr, hg, hcv, he0, hew⟩ := hc
  obtain ⟨hz2, hv, hb3, hw, hw2, hv2⟩ := hb
  cases pl <;> cases ql <;> simp at hloc
  · -- roundStart: c := 3z − 3 against v := 3; t := 3z
    simp only [Program.step, step, Corr]
    simp
    omega
  · -- xTop: e0 += t against b += 3z; e := e0 − 3 against w := 3
    simp at hnr hcv he0
    simp only [Program.step, step, Corr]
    simp
    omega
  · -- yTop
    simp at hnr hg hcv he0 hew hv hb3 hw hw2
    obtain ⟨hh, hd, ht⟩ := hnr
    simp only [Program.step, step]
    rw [← hg, hh]
    by_cases h0 : qr.g = 0
    · simp only [h0, if_true]
      by_cases h3 : pr.h + 1 = 3
      · simp only [if_pos h3, Corr]
        simp [hz, hd0, hd, ht]
      · simp only [if_neg h3, Corr]
        simp [hz, hd0, hd, ht, hg, hcv, he0]
    · simp only [h0, if_false]
      have hiff : (qr.g + pr.w < pr.b) ↔ (qr.g < qr.e) := by omega
      by_cases hlt : qr.g < qr.e
      · rw [if_pos (hiff.mpr hlt), if_pos hlt]
        simp [Corr, hz, hd0, hh, hd, ht, hg, hcv, he0]
      · rw [if_neg (fun h => hlt (hiff.mp h)), if_neg hlt]
        have hw2' := hw2 (by rw [← hg]; exact h0) (by omega)
        simp [Corr, hz, hd0, hh, hd, ht, hcv, he0]
        omega
  · -- xNext
    simp at hnr hg hcv he0 hv hv2
    simp only [Program.step, step]
    have hiff : (pr.d + pr.v < 3 * pr.z) ↔ (qr.d < qr.c) := by omega
    by_cases hlt : qr.d < qr.c
    · rw [if_pos (hiff.mpr hlt), if_pos hlt]
      simp [Corr]
      omega
    · rw [if_neg (fun h => hlt (hiff.mp h)), if_neg hlt]
      simp [Corr]
      omega
  · -- halted
    simp only [Program.step, step, Corr]
    exact ⟨trivial, hz, hd0, hnr, hg, hcv, he0, hew⟩

/-- Corresponding states are at the same location; in particular they halt together. -/
theorem corr_loc (p : Program.State) (q : State) (hc : Corr p q) :
    (p.loc = .halted ↔ q.loc = .halted) := by
  obtain ⟨pl, pr⟩ := p
  obtain ⟨ql, qr⟩ := q
  obtain ⟨hloc, -⟩ := hc
  cases pl <;> cases ql <;> simp at hloc ⊢

/-- **`Program2` runs in lockstep with `Program`** as long as the bounds hold along the way. The
bounds are `Program`-side facts; `Loops.lean` and `Round.lean` establish them wherever the
program is, so this is the whole equivalence modulo that bookkeeping. -/
theorem corr_run (n : ℕ) (hb : ∀ i, i < n → Bounds (Program.run i)) :
    Corr (Program.run n) (run n) := by
  induction n with
  | zero => exact corr_start
  | succ n ih =>
    have h := ih (fun i hi => hb i (by omega))
    simp only [Program.run, run, Function.iterate_succ_apply'] at h ⊢
    exact corr_step _ _ h (hb n (by omega))

end BBLadder.Markov.Program2
