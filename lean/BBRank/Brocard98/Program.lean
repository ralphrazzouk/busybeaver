import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic
import BBRank.Brocard.Program

/-!
# The 98-state Brocard search: fourth-hit halt, odd numbers via the loop counter

The 114-state machine skips `n ≤ 7` with a countdown and halts on the first square. This program
tests every `n ≥ 1` and halts on the *fourth* square `n! + 1`: since exactly the three `n = 4, 5, 7`
below `8` are squares, a fourth exists iff Brocard's problem fails. Registers `n f h r w`:

    roundStart: r := f + 1; w := 0; goto test
    test:       if r = 0 then (hit) if h = 0 then halt else h -= 1; goto advance
                else r -= 1; goto sub                      (the loop's own decnz)
    sub:        if w = 0 then w := w₀ + 2 ... see below; goto test
                else if r = 0 then goto advance            (r < w + 1: not a square)
                else r -= 1; w -= 1; goto sub
    advance:    n += 1; f := f * (n + 1)... (n already incremented) ; goto roundStart

We model `sub` at the level of one whole subtraction: from `test` with `r > 0`, the pair
`(r − 1, w)` is reduced to `(r − 1 − w, w + 2)` if `r − 1 ≥ w`, else the round ends. The machine's
inner loop is proved to implement this in `Refine98` (lemma `sub_loop`). The invariant at `test`
after `k` subtractions from `r₀ = f + 1` is `r + k² = f + 1` and `w = 2k`, so the odd numbers
`1, 3, 5, …` are supplied as `1 + w`.
-/

namespace BBRank.Brocard98

open BBRank.Brocard (BrocardConjecture CounterexampleAt brocard_iff)

namespace Program

structure Regs where
  n : ℕ
  f : ℕ
  h : ℕ
  r : ℕ
  w : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | test | advance | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

/-- `n = 1, f = 1, h = 3`. -/
def start : State := ⟨.roundStart, ⟨1, 1, 3, 0, 0⟩⟩

def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r => ⟨.test, { r with r := r.f + 1, w := 0 }⟩
  | .test, r =>
    if r.r = 0 then
      (if r.h = 0 then ⟨.halted, r⟩ else ⟨.advance, { r with h := r.h - 1 }⟩)
    else if r.r - 1 < r.w then ⟨.advance, r⟩
    else ⟨.test, { r with r := r.r - 1 - r.w, w := r.w + 2 }⟩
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

theorem step_roundStart (r : Regs) : step ⟨.roundStart, r⟩ = ⟨.test, { r with r := r.f + 1, w := 0 }⟩ := rfl
theorem step_test (r : Regs) : step ⟨.test, r⟩ =
    if r.r = 0 then (if r.h = 0 then ⟨.halted, r⟩ else ⟨.advance, { r with h := r.h - 1 }⟩)
    else if r.r - 1 < r.w then ⟨.advance, r⟩
    else ⟨.test, { r with r := r.r - 1 - r.w, w := r.w + 2 }⟩ := rfl
theorem step_advance (r : Regs) :
    step ⟨.advance, r⟩ = ⟨.roundStart, { r with n := r.n + 1, f := r.f * (r.n + 1) }⟩ := rfl

/-! ## The square test -/

/-- `v` is not a square when it lies strictly between consecutive squares. -/
theorem not_square_between (v k : ℕ) (h1 : k * k < v) (h2 : v < (k + 1) * (k + 1)) :
    ¬ ∃ m, v = m * m := by
  rintro ⟨m, rfl⟩
  have hkm : k < m := by nlinarith
  have hmk : m < k + 1 := by nlinarith
  omega

/-- Invariant at `test` after `k` subtractions from `v = f + 1`: `r + k² = v`, `w = 2k`. -/
def TInv (v k : ℕ) (r : Regs) : Prop := r.r + k * k = v ∧ r.w = 2 * k

/-- From `test` with the invariant: reaches `test` with `r = 0` iff `v` is a square (the hit is
then decided by `h`), else reaches `advance` with `n, f, h` unchanged. -/
theorem test_run (v : ℕ) : ∀ (fuel k : ℕ) (r : Regs), v - k * k ≤ fuel → TInv v k r →
    ((∃ m, v = m * m) → ∃ r', r'.n = r.n ∧ r'.f = r.f ∧ r'.h = r.h ∧ r'.r = 0 ∧ Reaches ⟨.test, r⟩ ⟨.test, r'⟩) ∧
    ((¬ ∃ m, v = m * m) → ∃ r', r'.n = r.n ∧ r'.f = r.f ∧ r'.h = r.h ∧ Reaches ⟨.test, r⟩ ⟨.advance, r'⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k r hf ⟨hr, hw⟩
    have hr0 : r.r = 0 := by omega
    exact ⟨fun _ => ⟨r, rfl, rfl, rfl, hr0, Reaches.refl _⟩, fun hno => absurd ⟨k, by omega⟩ hno⟩
  | succ fuel ih =>
    intro k r hf ⟨hr, hw⟩
    by_cases hr0 : r.r = 0
    · exact ⟨fun _ => ⟨r, rfl, rfl, rfl, hr0, Reaches.refl _⟩, fun hno => absurd ⟨k, by omega⟩ hno⟩
    · by_cases hlt : r.r - 1 < r.w
      · have hnsq : ¬ ∃ m, v = m * m :=
          not_square_between v k (by omega) (by
            have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
            omega)
        exact ⟨fun hsq => absurd hsq hnsq,
          fun _ => ⟨r, rfl, rfl, rfl, ⟨1, by simp [step_test, hr0, hlt]⟩⟩⟩
      · push_neg at hlt
        set r2 : Regs := { r with r := r.r - 1 - r.w, w := r.w + 2 } with hr2
        have hstep : step ⟨.test, r⟩ = ⟨.test, r2⟩ := by
          simp [step_test, hr0, not_lt.mpr hlt, hr2]
        have hsq1 : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
        have hinv' : TInv v (k + 1) r2 := ⟨by simp only [hr2]; omega, by simp only [hr2]; omega⟩
        have hf' : v - (k + 1) * (k + 1) ≤ fuel := by omega
        obtain ⟨h1, h2⟩ := ih (k + 1) r2 hf' hinv'
        refine ⟨fun hsq => ?_, fun hno => ?_⟩
        · obtain ⟨r', a, b, c, d, hr'⟩ := h1 hsq
          exact ⟨r', a, b, c, d, (Reaches.one _).trans (hstep ▸ hr')⟩
        · obtain ⟨r', a, b, c, hr'⟩ := h2 hno
          exact ⟨r', a, b, c, (Reaches.one _).trans (hstep ▸ hr')⟩

/-! ## Rounds and the hit counter -/

/-- Invariant at `roundStart`: `f = n!`, `n ≥ 1`, and `h = 3 − #{k ∈ {4,5,7} : k < n}`. -/
def RInv (r : Regs) : Prop :=
  r.f = r.n.factorial ∧ 1 ≤ r.n ∧ r.h + ((Finset.filter (· < r.n) {4, 5, 7}).card) = 3

theorem start_inv : RInv start.r := by
  simp [RInv, start]
  decide

/-- The three known solutions, as a fact about factorials below `8`. -/
theorem square_below_8 (n : ℕ) (hn : 1 ≤ n) (h8 : n < 8) :
    (∃ m, n.factorial + 1 = m * m) ↔ n ∈ ({4, 5, 7} : Finset ℕ) := by
  have ns : ∀ v k : ℕ, k * k < v → v < (k + 1) * (k + 1) → ∀ m, ¬ v = m * m :=
    fun v k h1 h2 m hm => not_square_between v k h1 h2 ⟨m, hm⟩
  interval_cases n
  · simp [Nat.factorial]; exact ns 2 1 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ns 3 1 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ns 7 2 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ⟨5, by norm_num⟩
  · simp [Nat.factorial]; exact ⟨11, by norm_num⟩
  · simp [Nat.factorial]; exact ns 721 26 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ⟨71, by norm_num⟩

/-- One round from `roundStart`. -/
theorem round (r : Regs) (hinv : RInv r) :
    (CounterexampleAt r.n → ∃ r', Reaches ⟨.roundStart, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt r.n → ∃ r', RInv r' ∧ r'.n = r.n + 1 ∧
      Reaches ⟨.roundStart, r⟩ ⟨.roundStart, r'⟩) := by
  obtain ⟨hf, hn1, hh⟩ := hinv
  have hstep : step ⟨.roundStart, r⟩ = ⟨.test, { r with r := r.f + 1, w := 0 }⟩ := step_roundStart r
  have hinv1 : TInv (r.f + 1) 0 { r with r := r.f + 1, w := 0 } := ⟨by simp, by simp⟩
  obtain ⟨hsq, hnsq⟩ := test_run (r.f + 1) (r.f + 1) 0 _ (by simp) hinv1
  -- the successor after `advance`
  have hadv : ∀ r' : Regs, r'.n = r.n ∧ r'.f = r.f → step ⟨.advance, r'⟩ =
      ⟨.roundStart, { r' with n := r.n + 1, f := r.f * (r.n + 1) }⟩ := by
    intro r' ⟨a, b⟩; rw [step_advance, a, b]
  have hfact : r.f * (r.n + 1) = (r.n + 1).factorial := by rw [hf, Nat.factorial_succ]; ring
  by_cases hex : ∃ m, r.f + 1 = m * m
  · -- a square: hit
    obtain ⟨r', a, b, c, d, hr'⟩ := hsq hex
    simp only [] at a b c
    have hsq' : ∃ m, r.n.factorial + 1 = m * m := by rw [← hf]; exact hex
    by_cases hc : CounterexampleAt r.n
    · -- n ≥ 8: this is the fourth hit, h must be 0
      have h8 : 8 ≤ r.n := hc.1
      have hcard : (Finset.filter (· < r.n) {4, 5, 7}).card = 3 := by
        rw [Finset.filter_true_of_mem]; · rfl
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
      have hh0 : r'.h = 0 := by rw [c]; omega
      refine ⟨fun _ => ⟨r', ?_⟩, fun hno => absurd hc hno⟩
      refine ((Reaches.one _).trans (hstep ▸ hr')).trans ⟨1, ?_⟩
      simp [step_test, d, hh0]
    · -- n < 8 and a square: one of 4, 5, 7; h > 0, consume it
      have h8 : r.n < 8 := by
        by_contra h; exact hc ⟨by omega, hsq'⟩
      have hmem : r.n ∈ ({4, 5, 7} : Finset ℕ) := (square_below_8 r.n hn1 h8).mp hsq'
      have hcard_lt : (Finset.filter (· < r.n) {4, 5, 7}).card < 3 := by
        have : (Finset.filter (· < r.n) {4, 5, 7}) ⊂ {4, 5, 7} := by
          refine Finset.filter_ssubset.mpr ⟨r.n, hmem, by simp⟩
        exact lt_of_lt_of_le (Finset.card_lt_card this) (by decide)
      have hhpos : 0 < r'.h := by rw [c]; omega
      have hnext : (Finset.filter (· < r.n + 1) {4, 5, 7}).card = (Finset.filter (· < r.n) {4, 5, 7}).card + 1 := by
        have : Finset.filter (· < r.n + 1) ({4, 5, 7} : Finset ℕ) = insert r.n (Finset.filter (· < r.n) {4, 5, 7}) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hlt⟩
            rcases Nat.lt_or_ge x r.n with h | h
            · exact Or.inr ⟨hx, h⟩
            · exact Or.inl (by omega)
          · rintro (rfl | ⟨hx, hlt⟩)
            · exact ⟨by simpa using hmem, by omega⟩
            · exact ⟨hx, by omega⟩
        rw [this, Finset.card_insert_of_not_mem (by simp)]
      refine ⟨fun hc' => absurd hc' hc, fun _ => ?_⟩
      set r2 : Regs := { r' with h := r'.h - 1 } with hr2
      have hs2 : step ⟨.test, r'⟩ = ⟨.advance, r2⟩ := by
        simp [step_test, d, Nat.pos_iff_ne_zero.mp hhpos, hr2]
      refine ⟨{ r2 with n := r.n + 1, f := r.f * (r.n + 1) }, ⟨?_, by simp, ?_⟩, by simp, ?_⟩
      · show r.f * (r.n + 1) = (r.n + 1).factorial; exact hfact
      · show r2.h + (Finset.filter (· < r.n + 1) {4, 5, 7}).card = 3
        rw [hnext, hr2]; simp only; rw [c]; omega
      · refine (((Reaches.one _).trans (hstep ▸ hr')).trans (Reaches.one _)).trans ?_
        rw [hs2]
        exact ⟨1, by rw [Function.iterate_one, hadv r2 ⟨by rw [hr2]; exact a, by rw [hr2]; exact b⟩]⟩
  · -- not a square: no counterexample at n, advance
    obtain ⟨r', a, b, c, hr'⟩ := hnsq hex
    simp only [] at a b c
    have hnc : ¬ CounterexampleAt r.n := by
      rintro ⟨_, m, hm⟩; exact hex ⟨m, by rw [hf]; exact hm⟩
    have hnotmem : r.n ∉ ({4, 5, 7} : Finset ℕ) := by
      intro hmem
      have : r.n < 8 := by simp at hmem; omega
      exact hex (by rw [hf]; exact (square_below_8 r.n hn1 this).mpr hmem)
    have hnext : (Finset.filter (· < r.n + 1) {4, 5, 7}).card = (Finset.filter (· < r.n) {4, 5, 7}).card := by
      congr 1; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩; refine ⟨hx, ?_⟩
        rcases Nat.lt_or_ge x r.n with h | h
        · exact h
        · exfalso; have : x = r.n := by omega
          exact hnotmem (this ▸ hx)
      · rintro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
    refine ⟨fun hc => absurd hc hnc, fun _ => ⟨{ r' with n := r.n + 1, f := r.f * (r.n + 1) }, ⟨?_, by simp, ?_⟩, by simp, ?_⟩⟩
    · show r.f * (r.n + 1) = (r.n + 1).factorial; exact hfact
    · show r'.h + (Finset.filter (· < r.n + 1) {4, 5, 7}).card = 3
      rw [hnext, c]; exact hh
    · refine ((Reaches.one _).trans (hstep ▸ hr')).trans ⟨1, ?_⟩
      rw [Function.iterate_one, hadv r' ⟨a, b⟩]

/-! ## The main theorem -/

theorem halted_absorbing (r : Regs) (m : ℕ) : step^[m] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [run, hm, hs]⟩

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
    classical
    have hex : ∃ n, CounterexampleAt n := ⟨n, hn⟩
    set n₀ := Nat.find hex with hn₀
    have hc : CounterexampleAt n₀ := Nat.find_spec hex
    have hmin : ∀ m, m < n₀ → ¬ CounterexampleAt m := fun m h => Nat.find_min hex h
    have h8 : 8 ≤ n₀ := hc.1
    obtain ⟨r, a, hinv, hrn, _, ha⟩ := reach_round_steps (n₀ - 1) (fun m hm => hmin m (by omega))
    have hrn' : r.n = n₀ := by omega
    obtain ⟨r', hr'⟩ := (round r hinv).1 (hrn' ▸ hc)
    have hreach : Reaches start ⟨.roundStart, r⟩ := ⟨a, ha⟩
    exact halts_of_reaches (hreach.trans hr') rfl

end Program

end BBRank.Brocard98
