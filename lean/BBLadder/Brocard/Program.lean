import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Brocard's problem, and the register program that searches for a counterexample

Brocard's problem: `n! + 1` is a perfect square only for `n ∈ {4, 5, 7}`. The compiled machine
starts testing at `n = 8` (a countdown register `k = 7` skips the first seven rounds), so it halts
iff some `n ≥ 8` has `n! + 1 = m²`.

The square test is by odd numbers: subtract `1, 3, 5, …` from `f + 1`; the remainder reaches
exactly `0` iff `f + 1` is a square, and drops below the next odd number otherwise.

The program (`problems/brocard/reference.py`, compiled by `brocard_tme.py`), as a small-step
machine on registers `n f k r w`:

    roundStart: if k > 0 then k -= 1; goto advance else r := f + 1; w := 1; goto test
    test:       if r = 0 then halt
                else if r < w then goto advance
                else r -= w; w += 2; goto test
    advance:    n += 1; f := f * n; goto roundStart
-/

namespace BBLadder.Brocard

/-- The statement. -/
def BrocardConjecture : Prop := ∀ n m : ℕ, 8 ≤ n → n.factorial + 1 ≠ m * m

/-- A counterexample at `n`. -/
def CounterexampleAt (n : ℕ) : Prop := 8 ≤ n ∧ ∃ m, n.factorial + 1 = m * m

theorem brocard_iff : BrocardConjecture ↔ ¬ ∃ n, CounterexampleAt n := by
  unfold BrocardConjecture CounterexampleAt
  push_neg
  constructor
  · intro h n hn m; exact h n m hn
  · intro h n m hn; exact h n hn m

namespace Program

structure Regs where
  n : ℕ
  f : ℕ
  k : ℕ
  r : ℕ
  w : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | test | advance | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

/-- `n = 1, f = 1, k = 7`. -/
def start : State := ⟨.roundStart, ⟨1, 1, 7, 0, 0⟩⟩

def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r =>
    if 0 < r.k then ⟨.advance, { r with k := r.k - 1 }⟩
    else ⟨.test, { r with r := r.f + 1, w := 1 }⟩
  | .test, r =>
    if r.r = 0 then ⟨.halted, r⟩
    else if r.r < r.w then ⟨.advance, r⟩
    else ⟨.test, { r with r := r.r - r.w, w := r.w + 2 }⟩
  | .advance, r => ⟨.roundStart, { r with n := r.n + 1, f := r.f * (r.n + 1) }⟩

def run (i : ℕ) : State := step^[i] start

def halts : Prop := ∃ i, (run i).loc = .halted

def Reaches (s s' : State) : Prop := ∃ n, step^[n] s = s'

theorem Reaches.refl (s : State) : Reaches s s := ⟨0, rfl⟩
theorem Reaches.one (s : State) : Reaches s (step s) := ⟨1, rfl⟩
theorem Reaches.trans {a b c : State} (h1 : Reaches a b) (h2 : Reaches b c) : Reaches a c := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k + m, Function.iterate_add_apply _ _ _ _⟩

theorem step_roundStart (r : Regs) : step ⟨.roundStart, r⟩ =
    if 0 < r.k then ⟨.advance, { r with k := r.k - 1 }⟩
    else ⟨.test, { r with r := r.f + 1, w := 1 }⟩ := rfl
theorem step_test (r : Regs) : step ⟨.test, r⟩ =
    if r.r = 0 then ⟨.halted, r⟩
    else if r.r < r.w then ⟨.advance, r⟩
    else ⟨.test, { r with r := r.r - r.w, w := r.w + 2 }⟩ := rfl
theorem step_advance (r : Regs) :
    step ⟨.advance, r⟩ = ⟨.roundStart, { r with n := r.n + 1, f := r.f * (r.n + 1) }⟩ := rfl

/-- The registers the test does not touch. -/
def SameOuter (r r' : Regs) : Prop := r'.n = r.n ∧ r'.f = r.f ∧ r'.k = r.k

/-! ## The square test by odd numbers -/

/-- Invariant at `test` after `j` subtractions from `v`: `r + j² = v`, `w = 2j + 1`. -/
def TInv (v j : ℕ) (r : Regs) : Prop := r.r + j * j = v ∧ r.w = 2 * j + 1

/-- **The test terminates.** It halts iff `v` is a perfect square; otherwise it reaches `advance`
with the outer registers unchanged. Induction on `v - j²`. -/
theorem test_run (v : ℕ) : ∀ (fuel j : ℕ) (r : Regs), v - j * j ≤ fuel → TInv v j r →
    ((∃ m, v = m * m) → ∃ r', Reaches ⟨.test, r⟩ ⟨.halted, r'⟩) ∧
    ((¬ ∃ m, v = m * m) → ∃ r', SameOuter r r' ∧ Reaches ⟨.test, r⟩ ⟨.advance, r'⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j r hf hinv
    obtain ⟨hr, hw⟩ := hinv
    have hr0 : r.r = 0 := by omega
    exact ⟨fun _ => ⟨r, ⟨1, by simp [step_test, hr0]⟩⟩, fun hno => absurd ⟨j, by omega⟩ hno⟩
  | succ fuel ih =>
    intro j r hf hinv
    obtain ⟨hr, hw⟩ := hinv
    by_cases hr0 : r.r = 0
    · exact ⟨fun _ => ⟨r, ⟨1, by simp [step_test, hr0]⟩⟩, fun hno => absurd ⟨j, by omega⟩ hno⟩
    · by_cases hlt : r.r < r.w
      · have hnsq : ¬ ∃ m, v = m * m := by
          rintro ⟨m, hm⟩
          have h1 : j * j < v := by omega
          have h2 : v < (j + 1) * (j + 1) := by nlinarith
          have hjm : j < m := by nlinarith
          have hmj : m < j + 1 := by nlinarith
          omega
        exact ⟨fun hsq => absurd hsq hnsq,
          fun _ => ⟨r, ⟨rfl, rfl, rfl⟩, ⟨1, by simp [step_test, hr0, hlt]⟩⟩⟩
      · push_neg at hlt
        set r2 : Regs := { r with r := r.r - r.w, w := r.w + 2 } with hr2
        have hstep : step ⟨.test, r⟩ = ⟨.test, r2⟩ := by
          simp [step_test, hr0, not_lt.mpr hlt, hr2]
        have hsq1 : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by ring
        have hinv' : TInv v (j + 1) r2 := ⟨by simp only [hr2]; omega, by simp only [hr2]; omega⟩
        have hf' : v - (j + 1) * (j + 1) ≤ fuel := by omega
        obtain ⟨h1, h2⟩ := ih (j + 1) r2 hf' hinv'
        refine ⟨fun hsq => ?_, fun hno => ?_⟩
        · obtain ⟨r', hr'⟩ := h1 hsq
          exact ⟨r', (Reaches.one _).trans (hstep ▸ hr')⟩
        · obtain ⟨r', hsame, hr'⟩ := h2 hno
          refine ⟨r', ?_, (Reaches.one _).trans (hstep ▸ hr')⟩
          obtain ⟨a, b, c⟩ := hsame
          exact ⟨a, b, c⟩

/-! ## Rounds -/

/-- The invariant at `roundStart`: `f = n!`, and `k + n = 8` while skipping (`k` counts down to
the first tested round, `n = 8`), `k = 0` and `8 ≤ n` afterwards. -/
def RInv (r : Regs) : Prop := r.f = r.n.factorial ∧ 1 ≤ r.n ∧ (r.k + r.n = 8 ∨ (r.k = 0 ∧ 8 ≤ r.n))

theorem start_inv : RInv start.r := by simp [RInv, start]

/-- One round from `roundStart`: either halts (a counterexample at `n`) or reaches the next
`roundStart` with `n + 1`. -/
theorem round (r : Regs) (hinv : RInv r) :
    (CounterexampleAt r.n → ∃ r', Reaches ⟨.roundStart, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt r.n → ∃ r', RInv r' ∧ r'.n = r.n + 1 ∧
      Reaches ⟨.roundStart, r⟩ ⟨.roundStart, r'⟩) := by
  obtain ⟨hf, hn1, hk⟩ := hinv
  by_cases hk0 : 0 < r.k
  · -- skipping: n ≤ 7, no counterexample possible
    have hn : r.n < 8 := by omega
    refine ⟨fun ⟨h8, _⟩ => absurd h8 (by omega), fun _ => ?_⟩
    refine ⟨{ r with k := r.k - 1, n := r.n + 1, f := r.f * (r.n + 1) }, ?_, rfl, ⟨2, ?_⟩⟩
    · refine ⟨?_, by show 1 ≤ r.n + 1; omega, ?_⟩
      · show r.f * (r.n + 1) = (r.n + 1).factorial
        rw [hf, Nat.factorial_succ]; ring
      · show r.k - 1 + (r.n + 1) = 8 ∨ (r.k - 1 = 0 ∧ 8 ≤ r.n + 1)
        omega
    · show step (step ⟨.roundStart, r⟩) = _
      rw [step_roundStart, if_pos hk0, step_advance]
  · -- testing: n ≥ 8
    have hk0' : r.k = 0 := by omega
    have hn8 : 8 ≤ r.n := by omega
    have hstep : step ⟨.roundStart, r⟩ = ⟨.test, { r with r := r.f + 1, w := 1 }⟩ := by
      rw [step_roundStart, if_neg hk0]
    have hinv1 : TInv (r.f + 1) 0 { r with r := r.f + 1, w := 1 } := ⟨by simp, by simp⟩
    obtain ⟨h1, h2⟩ := test_run (r.f + 1) (r.f + 1) 0 _ (by simp) hinv1
    refine ⟨fun ⟨_, hsq⟩ => ?_, fun hno => ?_⟩
    · obtain ⟨m, hm⟩ := hsq
      obtain ⟨r', hr'⟩ := h1 ⟨m, by rw [hf]; exact hm⟩
      exact ⟨r', (Reaches.one _).trans (hstep ▸ hr')⟩
    · have hnsq : ¬ ∃ m, r.f + 1 = m * m := by
        rintro ⟨m, hm⟩
        exact hno ⟨hn8, m, by rw [← hf]; exact hm⟩
      obtain ⟨r', ⟨hn', hf', hk'⟩, hr'⟩ := h2 hnsq
      simp only at hn' hf' hk'
      refine ⟨{ r' with n := r'.n + 1, f := r'.f * (r'.n + 1) }, ?_, by simp [hn'], ?_⟩
      · refine ⟨?_, by show 1 ≤ r'.n + 1; omega, Or.inr ⟨by show r'.k = 0; omega, by show 8 ≤ r'.n + 1; omega⟩⟩
        show r'.f * (r'.n + 1) = (r'.n + 1).factorial
        rw [hf', hn', hf, Nat.factorial_succ]; ring
      · have hlast : step ⟨.advance, r'⟩ = ⟨.roundStart, { r' with n := r'.n + 1, f := r'.f * (r'.n + 1) }⟩ :=
          step_advance r'
        exact ((Reaches.one _).trans (hstep ▸ hr')).trans (hlast ▸ Reaches.one _)

/-! ## The main theorem: the program halts iff there is a counterexample -/

theorem halted_absorbing (r : Regs) (m : ℕ) : step^[m] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [run, hm, hs]⟩

/-- Rounds reached: for every `j`, if no counterexample below `1 + j`, the program reaches
`roundStart` with `n = 1 + j` and the invariant. -/
theorem reach_round (j : ℕ) (hno : ∀ n, n < 1 + j → ¬ CounterexampleAt n) :
    ∃ r, RInv r ∧ r.n = 1 + j ∧ Reaches start ⟨.roundStart, r⟩ := by
  induction j with
  | zero => exact ⟨start.r, start_inv, rfl, Reaches.refl _⟩
  | succ j ih =>
    obtain ⟨r, hinv, hn, hr⟩ := ih (fun n hn => hno n (by omega))
    have hno' : ¬ CounterexampleAt r.n := hno r.n (by omega)
    obtain ⟨r', hinv', hn', hr'⟩ := (round r hinv).2 hno'
    exact ⟨r', hinv', by omega, hr.trans hr'⟩

/-- Each round takes at least one step, so reaching round `1 + j` takes at least `j` steps. -/
theorem reach_round_steps (j : ℕ) (hno : ∀ n, n < 1 + j → ¬ CounterexampleAt n) :
    ∃ r a, RInv r ∧ r.n = 1 + j ∧ j ≤ a ∧ step^[a] start = ⟨.roundStart, r⟩ := by
  induction j with
  | zero => exact ⟨start.r, 0, start_inv, rfl, le_refl _, rfl⟩
  | succ j ih =>
    obtain ⟨r, a, hinv, hn, hja, ha⟩ := ih (fun n hn => hno n (by omega))
    have hno' : ¬ CounterexampleAt r.n := hno r.n (by omega)
    obtain ⟨r', hinv', hn', ⟨b, hb⟩⟩ := (round r hinv).2 hno'
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · exfalso
        simp only [Function.iterate_zero, id_eq, State.mk.injEq, true_and] at hb
        rw [← hb] at hn'
        omega
      · exact h
    refine ⟨r', b + a, hinv', by omega, by omega, ?_⟩
    rw [Function.iterate_add_apply, ha, hb]

theorem counterexample_of_halts (h : halts) : ∃ n, CounterexampleAt n := by
  by_contra hno
  push_neg at hno
  obtain ⟨i, hi⟩ := h
  obtain ⟨r, a, _, _, hia, ha⟩ := reach_round_steps i (fun n _ => hno n)
  -- run a is roundStart, but run i is halted with i ≤ a: halted is absorbing
  obtain ⟨d, rfl⟩ : ∃ d, a = d + i := ⟨a - i, by omega⟩
  have e : step^[d + i] start = step^[d] (run i) := by simp [run, Function.iterate_add_apply]
  rw [e] at ha
  have hrun : run i = ⟨.halted, (run i).r⟩ := by
    cases h : run i with
    | mk loc rr => rw [h] at hi; simp only at hi; rw [hi]
  rw [hrun, halted_absorbing] at ha
  exact absurd ha (by simp)

theorem halts_iff : halts ↔ ∃ n, CounterexampleAt n := by
  constructor
  · exact counterexample_of_halts
  · rintro ⟨n, hn⟩
    -- let n₀ be the least counterexample; reach its round and halt there
    classical
    have hex : ∃ n, CounterexampleAt n := ⟨n, hn⟩
    set n₀ := Nat.find hex with hn₀
    have hc : CounterexampleAt n₀ := Nat.find_spec hex
    have hmin : ∀ m, m < n₀ → ¬ CounterexampleAt m := fun m h => Nat.find_min hex h
    have h8 : 8 ≤ n₀ := hc.1
    obtain ⟨r, hinv, hrn, hr⟩ := reach_round (n₀ - 1) (fun m hm => hmin m (by omega))
    have hrn' : r.n = n₀ := by omega
    obtain ⟨r', hr'⟩ := (round r hinv).1 (hrn' ▸ hc)
    exact halts_of_reaches (hr.trans hr') rfl

end Program

end BBLadder.Brocard
