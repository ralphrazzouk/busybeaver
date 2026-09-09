import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Legendre's conjecture, and the register program that searches for a counterexample

Legendre's conjecture: for every `n ≥ 1` there is a prime `p` with `n² < p < (n+1)²`. The
candidates for `n` are `n² + 1, …, n² + 2n`; the next integer is `(n+1)²`, which is skipped, so
a single running counter `p` visits every interval with no squaring. Primality is by trial
division: `p` is composite iff some `d ∈ [2, p)` divides it, `d ∣ p` being tested by repeated
subtraction.

The program (`problems/legendre/reference.py`, compiled by `legendre_tme.py`), as a small-step
machine. Registers: `n p cnt fnd d c r`. Locations mirror the machine's loop heads:

    roundStart: cnt := 2(n+1); n += 1; fnd := 0; goto candTop
    candTop:    if cnt = 0 then goto verdict
                else cnt -= 1; p += 1; d := 2; c := p − 2; goto divTop
    divTop:     if c = 0 then fnd += 1; goto candTop            (no divisor: p is prime)
                else c -= 1; r := p; goto modTop
    modTop:     if r = 0 then c := 0; d += 1; goto candTop      (d ∣ p: composite; leave `D`)
                else if r < d then d += 1; goto divTop          (remainder < d, nonzero: d ∤ p)
                else r -= d; goto modTop
    verdict:    if fnd = 0 then halt else fnd := 0; p += 1; goto roundStart
-/

namespace BBLadder.Legendre

def LegendreConjecture : Prop := ∀ n : ℕ, 1 ≤ n → ∃ p, p.Prime ∧ n * n < p ∧ p < (n + 1) * (n + 1)

def CounterexampleAt (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p, n * n < p → p < (n + 1) * (n + 1) → ¬ p.Prime

theorem legendre_iff : LegendreConjecture ↔ ¬ ∃ n, CounterexampleAt n := by
  unfold LegendreConjecture CounterexampleAt
  push_neg
  constructor
  · intro h n hn
    obtain ⟨p, hp, h1, h2⟩ := h n hn
    exact ⟨p, h1, h2, hp⟩
  · intro h n hn
    obtain ⟨p, h1, h2, hp⟩ := h n hn
    exact ⟨p, hp, h1, h2⟩

namespace Program

structure Regs where
  n : ℕ
  p : ℕ
  cnt : ℕ
  fnd : ℕ
  d : ℕ
  c : ℕ
  r : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | candTop | divTop | modTop | verdict | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

/-- `p = 1`; the first round handles `n = 1`. -/
def start : State := ⟨.roundStart, ⟨0, 1, 0, 0, 0, 0, 0⟩⟩

def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r => ⟨.candTop, { r with cnt := 2 * (r.n + 1), n := r.n + 1, fnd := 0 }⟩
  | .candTop, r =>
    if r.cnt = 0 then ⟨.verdict, r⟩
    else ⟨.divTop, { r with cnt := r.cnt - 1, p := r.p + 1, d := 2, c := r.p + 1 - 2 }⟩
  | .divTop, r =>
    if r.c = 0 then ⟨.candTop, { r with fnd := r.fnd + 1 }⟩
    else ⟨.modTop, { r with c := r.c - 1, r := r.p }⟩
  | .modTop, r =>
    if r.r = 0 then ⟨.candTop, { r with c := 0, d := r.d + 1 }⟩
    else if r.r < r.d then ⟨.divTop, { r with d := r.d + 1 }⟩
    else ⟨.modTop, { r with r := r.r - r.d }⟩
  | .verdict, r =>
    if r.fnd = 0 then ⟨.halted, r⟩
    else ⟨.roundStart, { r with fnd := 0, p := r.p + 1 }⟩

def run (i : ℕ) : State := step^[i] start
def halts : Prop := ∃ i, (run i).loc = .halted

def Reaches (s s' : State) : Prop := ∃ n, step^[n] s = s'
theorem Reaches.refl (s : State) : Reaches s s := ⟨0, rfl⟩
theorem Reaches.one (s : State) : Reaches s (step s) := ⟨1, rfl⟩
theorem Reaches.trans {a b c : State} (h1 : Reaches a b) (h2 : Reaches b c) : Reaches a c := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k + m, Function.iterate_add_apply _ _ _ _⟩

theorem step_roundStart (r : Regs) :
    step ⟨.roundStart, r⟩ = ⟨.candTop, { r with cnt := 2 * (r.n + 1), n := r.n + 1, fnd := 0 }⟩ := rfl
theorem step_candTop (r : Regs) : step ⟨.candTop, r⟩ =
    if r.cnt = 0 then ⟨.verdict, r⟩
    else ⟨.divTop, { r with cnt := r.cnt - 1, p := r.p + 1, d := 2, c := r.p + 1 - 2 }⟩ := rfl
theorem step_divTop (r : Regs) : step ⟨.divTop, r⟩ =
    if r.c = 0 then ⟨.candTop, { r with fnd := r.fnd + 1 }⟩
    else ⟨.modTop, { r with c := r.c - 1, r := r.p }⟩ := rfl
theorem step_modTop (r : Regs) : step ⟨.modTop, r⟩ =
    if r.r = 0 then ⟨.candTop, { r with c := 0, d := r.d + 1 }⟩
    else if r.r < r.d then ⟨.divTop, { r with d := r.d + 1 }⟩
    else ⟨.modTop, { r with r := r.r - r.d }⟩ := rfl
theorem step_verdict (r : Regs) : step ⟨.verdict, r⟩ =
    if r.fnd = 0 then ⟨.halted, r⟩ else ⟨.roundStart, { r with fnd := 0, p := r.p + 1 }⟩ := rfl

/-! ## The mod loop: `r := p; while r ≥ d: r -= d` decides `d ∣ p` -/

theorem mod_run (d : ℕ) (hd : 1 ≤ d) : ∀ (fuel : ℕ) (r : Regs), r.d = d → r.r ≤ fuel →
    (d ∣ r.r → Reaches ⟨.modTop, r⟩ ⟨.candTop, { r with c := 0, r := 0, d := d + 1 }⟩) ∧
    (¬ d ∣ r.r → ∃ r', r'.n = r.n ∧ r'.p = r.p ∧ r'.cnt = r.cnt ∧ r'.fnd = r.fnd ∧ r'.d = d + 1 ∧
      r'.c = r.c ∧ Reaches ⟨.modTop, r⟩ ⟨.divTop, r'⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hd' hr
    have hr0 : r.r = 0 := by omega
    refine ⟨fun _ => ⟨1, ?_⟩, fun hno => absurd (by rw [hr0]; exact dvd_zero d) hno⟩
    simp only [Function.iterate_one, step_modTop, hr0, if_true]
    congr 1
    cases r; simp_all
  | succ fuel ih =>
    intro r hd' hr
    by_cases hr0 : r.r = 0
    · refine ⟨fun _ => ⟨1, ?_⟩, fun hno => absurd (by rw [hr0]; exact dvd_zero d) hno⟩
      simp only [Function.iterate_one, step_modTop, hr0, if_true]
      congr 1
      cases r; simp_all
    · by_cases hlt : r.r < r.d
      · have hnd : ¬ d ∣ r.r := by
          intro h
          obtain ⟨k, hk⟩ := h
          rcases k with _ | k
          · simp at hk; exact hr0 hk
          · rw [hk, hd'] at hlt; nlinarith
        refine ⟨fun h => absurd h hnd, fun _ => ⟨{ r with d := r.d + 1 }, rfl, rfl, rfl, rfl, by simp [hd'], rfl, ⟨1, ?_⟩⟩⟩
        simp [step_modTop, hr0, hlt]
      · push_neg at hlt
        have hstep : step ⟨.modTop, r⟩ = ⟨.modTop, { r with r := r.r - r.d }⟩ := by
          simp [step_modTop, hr0, not_lt.mpr hlt]
        have hdvd : d ∣ r.r ↔ d ∣ r.r - r.d := by
          rw [hd'] at hlt ⊢
          constructor
          · intro h; exact (Nat.dvd_sub' h (dvd_refl d))
          · intro h; have := Nat.dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hlt] at this
        obtain ⟨h1, h2⟩ := ih { r with r := r.r - r.d } hd' (by simp; omega)
        refine ⟨fun h => ?_, fun hno => ?_⟩
        · have := h1 (hdvd.mp h)
          exact (Reaches.one _).trans (hstep ▸ this)
        · obtain ⟨r', a, b, c, e, f, g, hr'⟩ := h2 (fun h => hno (hdvd.mpr h))
          exact ⟨r', a, b, c, e, f, g, (Reaches.one _).trans (hstep ▸ hr')⟩

/-! ## The divisor loop: `d := 2; c := p − 2; while c ≠ 0: test d ∣ p; d += 1` decides primality -/

/-- Invariant at `divTop`: `d + c = p`, `d ≥ 2`, and no divisor in `[2, d)`. -/
def DInv (p : ℕ) (r : Regs) : Prop :=
  r.p = p ∧ r.d + r.c = p ∧ 2 ≤ r.d ∧ ∀ e, 2 ≤ e → e < r.d → ¬ e ∣ p

/-- The registers the primality test leaves alone. -/
def Outer (r r' : Regs) : Prop := r'.n = r.n ∧ r'.p = r.p ∧ r'.cnt = r.cnt

/-- No divisor in `[2, p)` means prime. -/
theorem prime_of_no_divisor (p : ℕ) (hp : 2 ≤ p) (hno : ∀ e, 2 ≤ e → e < p → ¬ e ∣ p) : p.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hp, fun e hep hdvd => ?_⟩
  by_contra hne
  rcases Nat.lt_or_ge e 2 with h2 | h2
  · interval_cases e
    · rw [zero_dvd_iff] at hdvd; omega
    · exact hne rfl
  · exact hno e h2 hep hdvd

/-- **Trial division decides primality.** From `divTop` with the invariant the program reaches
`candTop`, with `fnd` incremented iff `p` is prime. Induction on `c`. -/
theorem div_run (p : ℕ) (hp : 2 ≤ p) : ∀ (fuel : ℕ) (r : Regs), r.c ≤ fuel → DInv p r →
    ∃ r', Outer r r' ∧ r'.fnd = (if p.Prime then r.fnd + 1 else r.fnd) ∧
      Reaches ⟨.divTop, r⟩ ⟨.candTop, r'⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hc hinv
    obtain ⟨hrp, hdc, hd2, hno⟩ := hinv
    have hc0 : r.c = 0 := by omega
    have hprime : p.Prime := prime_of_no_divisor p hp (fun e h2 hlt => hno e h2 (by omega))
    refine ⟨{ r with fnd := r.fnd + 1 }, ⟨rfl, rfl, rfl⟩, by simp [hprime], ⟨1, ?_⟩⟩
    simp [step_divTop, hc0]
  | succ fuel ih =>
    intro r hc hinv
    obtain ⟨hrp, hdc, hd2, hno⟩ := hinv
    by_cases hc0 : r.c = 0
    · have hprime : p.Prime := prime_of_no_divisor p hp (fun e h2 hlt => hno e h2 (by omega))
      refine ⟨{ r with fnd := r.fnd + 1 }, ⟨rfl, rfl, rfl⟩, by simp [hprime], ⟨1, ?_⟩⟩
      simp [step_divTop, hc0]
    · -- test divisor d
      set r1 : Regs := { r with c := r.c - 1, r := r.p } with hr1
      have hstep : step ⟨.divTop, r⟩ = ⟨.modTop, r1⟩ := by simp [step_divTop, hc0, hr1]
      obtain ⟨h1, h2⟩ := mod_run r.d (by omega) r1.r r1 (by simp [hr1]) (le_refl _)
      by_cases hdvd : r.d ∣ p
      · -- composite
        have hnp : ¬ p.Prime := by
          intro hpr
          have := (Nat.prime_def_lt.mp hpr).2 r.d (by omega) hdvd
          omega
        have hd : r.d ∣ r1.r := by simp [hr1, hrp]; exact hdvd
        refine ⟨{ r1 with c := 0, r := 0, d := r.d + 1 }, ⟨rfl, rfl, rfl⟩, by simp [hnp, hr1],
          (Reaches.one _).trans (hstep ▸ h1 hd)⟩
      · have hnd : ¬ r.d ∣ r1.r := by simp [hr1, hrp]; exact hdvd
        obtain ⟨r2, a, b, c', e, f, g, hr2⟩ := h2 hnd
        have hinv2 : DInv p r2 := by
          refine ⟨by rw [b]; simp [hr1, hrp], by rw [f, g]; simp [hr1]; omega, by omega, fun e' h2' hlt => ?_⟩
          rcases Nat.lt_or_ge e' r.d with hl | hl
          · exact hno e' h2' hl
          · have : e' = r.d := by omega
            rw [this]; exact hdvd
        obtain ⟨r', hout, hfnd, hr'⟩ := ih r2 (by rw [g]; simp [hr1]; omega) hinv2
        refine ⟨r', ⟨by rw [hout.1, a], by rw [hout.2.1, b], by rw [hout.2.2, c']⟩, by rw [hfnd, e], ?_⟩
        exact ((Reaches.one _).trans (hstep ▸ hr2)).trans hr'

/-! ## The candidate loop -/

/-- Invariant at `candTop` for round `n`: `p = n² + 2n − cnt` (the counter has visited
`n² + 1 … p`), and `fnd` counts the primes found so far. -/
def CInv (n : ℕ) (r : Regs) : Prop :=
  r.n = n ∧ n * n ≤ r.p ∧ r.p + r.cnt = n * n + 2 * n ∧
  r.fnd = ((Finset.Ioc (n * n) r.p).filter Nat.Prime).card

theorem cand_run (n : ℕ) (hn : 1 ≤ n) : ∀ (fuel : ℕ) (r : Regs), r.cnt ≤ fuel → CInv n r →
    ∃ r', r'.n = n ∧ r'.p = n * n + 2 * n ∧
      r'.fnd = ((Finset.Ioc (n * n) (n * n + 2 * n)).filter Nat.Prime).card ∧
      Reaches ⟨.candTop, r⟩ ⟨.verdict, r'⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hc hinv
    obtain ⟨hrn, hlo, hpc, hf⟩ := hinv
    have hc0 : r.cnt = 0 := by omega
    have hp : r.p = n * n + 2 * n := by omega
    exact ⟨r, hrn, hp, by rw [hf, hp], ⟨1, by simp [step_candTop, hc0]⟩⟩
  | succ fuel ih =>
    intro r hc hinv
    obtain ⟨hrn, hlo, hpc, hf⟩ := hinv
    by_cases hc0 : r.cnt = 0
    · have hp : r.p = n * n + 2 * n := by omega
      exact ⟨r, hrn, hp, by rw [hf, hp], ⟨1, by simp [step_candTop, hc0]⟩⟩
    · set r1 : Regs := { r with cnt := r.cnt - 1, p := r.p + 1, d := 2, c := r.p + 1 - 2 } with hr1
      have hstep : step ⟨.candTop, r⟩ = ⟨.divTop, r1⟩ := by simp [step_candTop, hc0, hr1]
      have hp2 : 2 ≤ r.p + 1 := by nlinarith
      have hinv1 : DInv (r.p + 1) r1 := by
        refine ⟨by simp [hr1], by simp [hr1]; omega, by simp [hr1], fun e h2 hlt => ?_⟩
        simp [hr1] at hlt; omega
      obtain ⟨r2, ⟨a, b, c'⟩, hfnd, hr2⟩ := div_run (r.p + 1) hp2 r1.c r1 (le_refl _) hinv1
      have hinv2 : CInv n r2 := by
        refine ⟨by rw [a, hr1]; exact hrn, by rw [b, hr1]; simp; omega, by rw [b, c', hr1]; simp; omega, ?_⟩
        rw [hfnd, hf, b, hr1]
        simp only
        have hsplit : Finset.Ioc (n * n) (r.p + 1) = insert (r.p + 1) (Finset.Ioc (n * n) r.p) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_or_ge x (r.p + 1) with h | h
            · exact Or.inr ⟨h1, by omega⟩
            · exact Or.inl (by omega)
          · rintro (h | ⟨h1, h2⟩)
            · subst h; exact ⟨by omega, le_refl _⟩
            · exact ⟨h1, by omega⟩
        rw [hsplit, Finset.filter_insert]
        split_ifs with hpr
        · rw [Finset.card_insert_of_not_mem (by simp [Finset.mem_Ioc])]
        · rfl
      obtain ⟨r', h1, h2, h3, hr'⟩ := ih r2 (by rw [c', hr1]; simp; omega) hinv2
      exact ⟨r', h1, h2, h3, ((Reaches.one _).trans (hstep ▸ hr2)).trans hr'⟩

/-! ## Rounds

At `roundStart` for the round that will handle `n + 1` (register `n` holds `n`): `p = n * n + 2 * n + 1`
if `n ≥ 1` (the previous interval ended at `n² + 2n`, then `p += 1` skipped `(n+1)²`... no: after
the interval for `n` the counter is at `n² + 2n`, and `p += 1` moves it to `(n+1)²`; the next round
starts its candidates at `(n+1)² + 1`). So at `roundStart` with register `n`: `p = (n+1)² ` for
`n ≥ 1`, and `p = 1 = (0+1)²` at the start. Uniformly `p = (n + 1) * (n + 1)`. -/

def RInv (r : Regs) : Prop := r.p = (r.n + 1) * (r.n + 1)

theorem start_inv : RInv start.r := by simp [RInv, start]

/-- One round: from `roundStart` with register `n = m`, the program either halts (no prime in
`(m+1)², (m+2)²)`) or reaches the next `roundStart` with `n = m + 1`. -/
theorem round (r : Regs) (hinv : RInv r) :
    (CounterexampleAt (r.n + 1) → ∃ r', Reaches ⟨.roundStart, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt (r.n + 1) → ∃ r', RInv r' ∧ r'.n = r.n + 1 ∧
      Reaches ⟨.roundStart, r⟩ ⟨.roundStart, r'⟩) := by
  set m := r.n + 1 with hm
  have hstep : step ⟨.roundStart, r⟩ = ⟨.candTop, { r with cnt := 2 * m, n := m, fnd := 0 }⟩ :=
    step_roundStart r
  have hinv1 : CInv m { r with cnt := 2 * m, n := m, fnd := 0 } := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show m * m ≤ r.p; rw [hinv, hm]
    · show r.p + 2 * m = m * m + 2 * m; rw [hinv, hm]
    · show 0 = ((Finset.Ioc (m * m) r.p).filter Nat.Prime).card
      rw [hinv, hm]; simp
  obtain ⟨r', hn', hp', hf', hr'⟩ := cand_run m (by omega) _ _ (le_refl _) hinv1
  have hstep2 : step ⟨.verdict, r'⟩ =
      if r'.fnd = 0 then ⟨.halted, r'⟩ else ⟨.roundStart, { r' with fnd := 0, p := r'.p + 1 }⟩ :=
    step_verdict r'
  -- the count is zero iff there is no prime in the interval
  have hcount : r'.fnd = 0 ↔ CounterexampleAt m := by
    rw [hf', Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [Finset.mem_Ioc, CounterexampleAt]
    constructor
    · intro h
      refine ⟨by omega, fun p h1 h2 => h ⟨h1, by nlinarith⟩⟩
    · rintro ⟨_, h⟩ p ⟨h1, h2⟩
      exact h p h1 (by nlinarith)
  refine ⟨fun hc => ?_, fun hno => ?_⟩
  · refine ⟨r', ?_⟩
    have := ((Reaches.one _).trans (hstep ▸ hr'))
    refine this.trans ⟨1, ?_⟩
    simp only [Function.iterate_one, hstep2, if_pos (hcount.mpr hc)]
  · have hne : r'.fnd ≠ 0 := fun h => hno (hcount.mp h)
    refine ⟨{ r' with fnd := 0, p := r'.p + 1 }, ?_, by simp [hn'], ?_⟩
    · show r'.p + 1 = (r'.n + 1) * (r'.n + 1)
      rw [hp', hn', hm]; ring
    · have := ((Reaches.one _).trans (hstep ▸ hr'))
      refine this.trans ⟨1, ?_⟩
      simp only [Function.iterate_one, hstep2, if_neg hne]

/-! ## The main theorem -/

theorem halted_absorbing (r : Regs) (m : ℕ) : step^[m] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [run, hm, hs]⟩

theorem reach_round_steps (j : ℕ) (hno : ∀ n, 1 ≤ n → n ≤ j → ¬ CounterexampleAt n) :
    ∃ r a, RInv r ∧ r.n = j ∧ j ≤ a ∧ step^[a] start = ⟨.roundStart, r⟩ := by
  induction j with
  | zero => exact ⟨start.r, 0, start_inv, rfl, le_refl _, rfl⟩
  | succ j ih =>
    obtain ⟨r, a, hinv, hn, hja, ha⟩ := ih (fun n h1 h2 => hno n h1 (by omega))
    have hno' : ¬ CounterexampleAt (r.n + 1) := hno (r.n + 1) (by omega) (by omega)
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
  obtain ⟨r, a, _, _, hia, ha⟩ := reach_round_steps i (fun n _ _ => hno n)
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
    have h1 : 1 ≤ n₀ := hc.1
    obtain ⟨r, a, hinv, hrn, _, ha⟩ := reach_round_steps (n₀ - 1) (fun m hm1 hm2 => hmin m (by omega))
    have hrn' : r.n + 1 = n₀ := by omega
    obtain ⟨r', hr'⟩ := (round r hinv).1 (hrn' ▸ hc)
    have hreach : Reaches start ⟨.roundStart, r⟩ := ⟨a, ha⟩
    exact halts_of_reaches (hreach.trans hr') rfl

end Program

end BBLadder.Legendre
