import Mathlib.Tactic
import BBRank.Legendre.Program

/-!
# The 97-state Legendre search: no flags, no counters, divisors walked down

Registers `cnt w d r s t`. The abstract program has four locations, each a loop head of the machine:

    roundStart: t += cnt + 1; cnt := w + cnt + 2; w := 0; goto candTop
                (t = n² − 1 + … : at the head of round n, t + cnt = n² + 2n − 2n … see `RInv`)
    candTop:    if cnt = 0 then halt                       -- no prime in the interval
                else cnt −= 1; w += 1; r += t + 1; d += t; t := 0; goto divTop     -- P = t + 1
    divTop:     if d = 0 then goto roundStart              -- only D = 1 divided P: prime
                else d −= 1; r += t; t := 0; goto modTop   -- test D = d (the body sees D − 1)
    modTop:     if r = 0 then (if s = 0 then goto divTop else s := 0; goto candTop)   -- D ∣ P
                else if r − 1 < d + s then r := 0; d += s; s := 0; t += r; goto divTop      -- r < D
                else r := r − 1 − (d + s); t += 1 + (d + s); s := d + s; d := 0; goto modTop

Throughout the modulus `t + r = P` and `d + s + 1 = D`; on the exact exit `s = D − 1`, so `s = 0`
identifies `D = 1` (the last divisor, hence a prime) and `s > 0` a proper divisor. A prime leaves the
candidate loop at once; the round's tail then skips the remaining `cnt` candidates by adding them to
`t` and to `w`, so `w + cnt = 2n` throughout the round and `cnt := w + 2 = 2(n+1)` for the next.
-/

namespace BBRank.Legendre97

open BBRank.Legendre (LegendreConjecture CounterexampleAt legendre_iff)

namespace Program

structure Regs where
  cnt : ℕ
  w : ℕ
  d : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | candTop | divTop | modTop | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

/-- The all-zero register file, entered at the round's tail. -/
def start : State := ⟨.roundStart, ⟨0, 0, 0, 0, 0, 0⟩⟩

def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r => ⟨.candTop, { r with t := r.t + r.cnt + 1, cnt := r.w + r.cnt + 2, w := 0 }⟩
  | .candTop, r =>
    if r.cnt = 0 then ⟨.halted, r⟩
    else ⟨.divTop, { r with cnt := r.cnt - 1, w := r.w + 1, r := r.r + r.t + 1, d := r.d + r.t, t := 0 }⟩
  | .divTop, r =>
    if r.d = 0 then ⟨.roundStart, r⟩ else ⟨.modTop, { r with d := r.d - 1, r := r.r + r.t, t := 0 }⟩
  | .modTop, r =>
    if r.r = 0 then (if r.s = 0 then ⟨.divTop, r⟩ else ⟨.candTop, { r with s := 0 }⟩)
    else if r.r - 1 < r.d + r.s then ⟨.divTop, { r with r := 0, d := r.d + r.s, s := 0, t := r.t + r.r }⟩
    else ⟨.modTop, { r with r := r.r - 1 - (r.d + r.s), t := r.t + 1 + (r.d + r.s), s := r.d + r.s, d := 0 }⟩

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
    ⟨.candTop, { r with t := r.t + r.cnt + 1, cnt := r.w + r.cnt + 2, w := 0 }⟩ := rfl
theorem step_candTop (r : Regs) : step ⟨.candTop, r⟩ =
    if r.cnt = 0 then ⟨.halted, r⟩
    else ⟨.divTop, { r with cnt := r.cnt - 1, w := r.w + 1, r := r.r + r.t + 1, d := r.d + r.t, t := 0 }⟩ := rfl
theorem step_divTop (r : Regs) : step ⟨.divTop, r⟩ =
    if r.d = 0 then ⟨.roundStart, r⟩ else ⟨.modTop, { r with d := r.d - 1, r := r.r + r.t, t := 0 }⟩ := rfl
theorem step_modTop (r : Regs) : step ⟨.modTop, r⟩ =
    if r.r = 0 then (if r.s = 0 then ⟨.divTop, r⟩ else ⟨.candTop, { r with s := 0 }⟩)
    else if r.r - 1 < r.d + r.s then ⟨.divTop, { r with r := 0, d := r.d + r.s, s := 0, t := r.t + r.r }⟩
    else ⟨.modTop, { r with r := r.r - 1 - (r.d + r.s), t := r.t + 1 + (r.d + r.s), s := r.d + r.s, d := 0 }⟩ := rfl

/-! ## The modulus decides `D ∣ R` -/

/-- From `modTop` with `d + s + 1 = D`, `t + r = P`, and (`r ≠ 0` or `d = 0`): the exit has `t = P`,
`r = s = 0`; `D ∣ R` leads to `candTop` (D ≥ 2, composite) or `divTop` (D = 1) with `d = 0`, and
`¬ D ∣ R` to `divTop` with `d = D − 1`. -/
theorem mod_run (D P : ℕ) : ∀ (fuel : ℕ) (r : Regs), r.d + r.s + 1 = D → r.t + r.r = P →
    (r.r ≠ 0 ∨ r.d = 0) → r.r ≤ fuel →
    (D ∣ r.r → (2 ≤ D → Reaches ⟨.modTop, r⟩ ⟨.candTop, { r with t := P, r := 0, s := 0, d := 0 }⟩) ∧
                (D = 1 → Reaches ⟨.modTop, r⟩ ⟨.divTop, { r with t := P, r := 0, s := 0, d := 0 }⟩)) ∧
    (¬ D ∣ r.r → Reaches ⟨.modTop, r⟩ ⟨.divTop, { r with t := P, r := 0, s := 0, d := D - 1 }⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hD hP hnz hr
    have hr0 : r.r = 0 := by omega
    have hd0 : r.d = 0 := by omega
    refine ⟨fun _ => ⟨fun h2 => ⟨1, ?_⟩, fun h1 => ⟨1, ?_⟩⟩, fun hno => absurd (hr0 ▸ dvd_zero D) hno⟩
    · have hs : r.s ≠ 0 := by omega
      simp only [Function.iterate_one, step_modTop, hr0, if_true, hs, if_false]
      congr 1; cases r; simp_all; try omega
    · have hs : r.s = 0 := by omega
      simp only [Function.iterate_one, step_modTop, hr0, if_true, hs]
      congr 1; cases r; simp_all; try omega
  | succ fuel ih =>
    intro r hD hP hnz hr
    by_cases hr0 : r.r = 0
    · have hd0 : r.d = 0 := by omega
      refine ⟨fun _ => ⟨fun h2 => ⟨1, ?_⟩, fun h1 => ⟨1, ?_⟩⟩, fun hno => absurd (hr0 ▸ dvd_zero D) hno⟩
      · have hs : r.s ≠ 0 := by omega
        simp only [Function.iterate_one, step_modTop, hr0, if_true, hs, if_false]
        congr 1; cases r; simp_all; try omega
      · have hs : r.s = 0 := by omega
        simp only [Function.iterate_one, step_modTop, hr0, if_true, hs]
        congr 1; cases r; simp_all; try omega
    · by_cases hlt : r.r - 1 < r.d + r.s
      · have hnd : ¬ D ∣ r.r := by
          rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk; exact hr0 hk
          · have : D ≤ r.r := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
            omega
        refine ⟨fun h => absurd h hnd, fun _ => ⟨1, ?_⟩⟩
        simp only [Function.iterate_one, step_modTop, hr0, if_false, hlt, if_true]
        congr 1; cases r; simp_all; try omega
      · push_neg at hlt
        set r2 : Regs := { r with r := r.r - 1 - (r.d + r.s), t := r.t + 1 + (r.d + r.s), s := r.d + r.s, d := 0 }
          with hr2
        have hstep : step ⟨.modTop, r⟩ = ⟨.modTop, r2⟩ := by
          simp [step_modTop, hr0, not_lt.mpr hlt, hr2]
        have hDr : D ≤ r.r := by omega
        have hdvd : D ∣ r.r ↔ D ∣ r2.r := by
          have e : r2.r = r.r - D := by simp only [hr2]; omega
          rw [e]
          constructor
          · intro h; exact Nat.dvd_sub' h (dvd_refl D)
          · intro h; have := Nat.dvd_add h (dvd_refl D); rwa [Nat.sub_add_cancel hDr] at this
        obtain ⟨h1, h2⟩ := ih r2 (by simp only [hr2]; omega) (by simp only [hr2]; omega) (Or.inr rfl)
          (by simp only [hr2]; omega)
        have e1 : ({ r2 with t := P, r := 0, s := 0, d := 0 } : Regs) = { r with t := P, r := 0, s := 0, d := 0 } := by
          simp only [hr2]
        have e2 : ({ r2 with t := P, r := 0, s := 0, d := D - 1 } : Regs) = { r with t := P, r := 0, s := 0, d := D - 1 } := by
          simp only [hr2]
        refine ⟨fun h => ⟨fun h2' => ?_, fun h1' => ?_⟩, fun hno => ?_⟩
        · have := (h1 (hdvd.mp h)).1 h2'
          rw [e1] at this
          exact (Reaches.one _).trans (hstep ▸ this)
        · have := (h1 (hdvd.mp h)).2 h1'
          rw [e1] at this
          exact (Reaches.one _).trans (hstep ▸ this)
        · have := h2 (fun h' => hno (hdvd.mpr h'))
          rw [e2] at this
          exact (Reaches.one _).trans (hstep ▸ this)

/-! ## The divisor loop, counting down, decides primality -/

/-- Invariant at `divTop` for the candidate `P`: `t + r = P` (and `r = 0` once `d = 0`), `s = 0`,
`d < P`, and no divisor of `P` in `(d, P)` other than `1`. -/
def DInv (P : ℕ) (r : Regs) : Prop :=
  r.t + r.r = P ∧ (r.d = 0 → r.r = 0) ∧ r.s = 0 ∧ r.d < P ∧ ∀ e, r.d < e → e < P → 2 ≤ e → ¬ e ∣ P

open BBRank.Legendre.Program (prime_of_no_divisor) in
theorem div_run (P : ℕ) (hP : 2 ≤ P) : ∀ (fuel : ℕ) (r : Regs), r.d ≤ fuel → DInv P r →
    (P.Prime → Reaches ⟨.divTop, r⟩ ⟨.roundStart, { r with t := P, r := 0, s := 0, d := 0 }⟩) ∧
    (¬ P.Prime → Reaches ⟨.divTop, r⟩ ⟨.candTop, { r with t := P, r := 0, s := 0, d := 0 }⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hf ⟨hP', hr0, hs, hdP, hno⟩
    have hd0 : r.d = 0 := by omega
    have hprime : P.Prime := prime_of_no_divisor P hP (fun e h2 hlt => hno e (by omega) hlt h2)
    refine ⟨fun _ => ⟨1, ?_⟩, fun hnp => absurd hprime hnp⟩
    simp only [Function.iterate_one, step_divTop, hd0, if_true]
    congr 1; cases r; simp_all; try omega
  | succ fuel ih =>
    intro r hf ⟨hP', hr0, hs, hdP, hno⟩
    by_cases hd0 : r.d = 0
    · have hprime : P.Prime := prime_of_no_divisor P hP (fun e h2 hlt => hno e (by omega) hlt h2)
      refine ⟨fun _ => ⟨1, ?_⟩, fun hnp => absurd hprime hnp⟩
      simp only [Function.iterate_one, step_divTop, hd0, if_true]
      congr 1; cases r; simp_all; try omega
    · set r1 : Regs := { r with d := r.d - 1, r := r.r + r.t, t := 0 } with hr1
      have hstep : step ⟨.divTop, r⟩ = ⟨.modTop, r1⟩ := by simp [step_divTop, hd0, hr1]
      obtain ⟨h1, h2⟩ := mod_run r.d P r1.r r1 (by simp only [hr1]; omega) (by simp only [hr1]; omega)
        (Or.inl (by simp only [hr1]; omega)) (le_refl _)
      have hr1P : r1.r = P := by simp only [hr1]; omega
      by_cases hdvd : r.d ∣ P
      · rcases Nat.lt_or_ge r.d 2 with hlt | hge
        · -- D = 1: the last divisor; the loop head is reached with d = 0 and decides prime
          have hd1 : r.d = 1 := by omega
          have hreach := (h1 (hr1P ▸ hdvd)).2 hd1
          have hinv0 : DInv P { r1 with t := P, r := 0, s := 0, d := 0 } :=
            ⟨by simp, fun _ => rfl, rfl, by simp; omega, fun e he heP h2 => hno e (by omega) heP h2⟩
          obtain ⟨ih1, ih2⟩ := ih _ (by simp) hinv0
          refine ⟨fun hp => ?_, fun hnp => ?_⟩
          · have := ih1 hp
            simp only [hr1] at this
            exact ((Reaches.one _).trans (hstep ▸ hreach)).trans this
          · have := ih2 hnp
            simp only [hr1] at this
            exact ((Reaches.one _).trans (hstep ▸ hreach)).trans this
        · -- a proper divisor: composite
          have hnp : ¬ P.Prime := by
            intro hpr
            have := (Nat.prime_def_lt.mp hpr).2 r.d hdP hdvd
            omega
          have hreach := (h1 (hr1P ▸ hdvd)).1 hge
          refine ⟨fun hp => absurd hp hnp, fun _ => ?_⟩
          simp only [hr1] at hreach
          exact (Reaches.one _).trans (hstep ▸ hreach)
      · have hreach := h2 (hr1P ▸ hdvd)
        have hinv2 : DInv P { r1 with t := P, r := 0, s := 0, d := r.d - 1 } := by
          refine ⟨by simp, fun _ => rfl, rfl, by simp; omega, fun e he heP h2 => ?_⟩
          simp only at he
          rcases Nat.lt_or_ge r.d e with hl | hl
          · exact hno e hl heP h2
          · have : e = r.d := by omega
            rw [this]; exact hdvd
        obtain ⟨ih1, ih2⟩ := ih _ (by simp; omega) hinv2
        refine ⟨fun hp => ?_, fun hnp => ?_⟩
        · have := ih1 hp
          simp only [hr1] at this hreach
          exact ((Reaches.one _).trans (hstep ▸ hreach)).trans this
        · have := ih2 hnp
          simp only [hr1] at this hreach
          exact ((Reaches.one _).trans (hstep ▸ hreach)).trans this

/-! ## The candidate loop -/

/-- Invariant at `candTop` for round `n`: `t + cnt = n² + 2n`, `w + cnt = 2n`, `d = r = s = 0`, and
no prime in `(n², t]`. -/
def CInv (n : ℕ) (r : Regs) : Prop :=
  r.t + r.cnt = n * n + 2 * n ∧ r.w + r.cnt = 2 * n ∧ r.d = 0 ∧ r.r = 0 ∧ r.s = 0 ∧
  n * n ≤ r.t ∧ ∀ p, n * n < p → p ≤ r.t → ¬ p.Prime

/-- Invariant at `roundStart` after round `n` (`n = 0` at the start): `t + cnt = n² + 2n`,
`w + cnt = 2n`, scratch clear. -/
def RInv (n : ℕ) (r : Regs) : Prop :=
  r.t + r.cnt = n * n + 2 * n ∧ r.w + r.cnt = 2 * n ∧ r.d = 0 ∧ r.r = 0 ∧ r.s = 0

theorem cand_run (n : ℕ) (hn : 1 ≤ n) : ∀ (fuel : ℕ) (r : Regs), r.cnt ≤ fuel → CInv n r →
    (CounterexampleAt n → Reaches ⟨.candTop, r⟩ ⟨.halted, { r with cnt := 0, t := n * n + 2 * n, w := 2 * n }⟩) ∧
    (¬ CounterexampleAt n → ∃ r', RInv n r' ∧ Reaches ⟨.candTop, r⟩ ⟨.roundStart, r'⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hf ⟨h1, h2, hd, hr, hs, hlo, hno⟩
    have hc0 : r.cnt = 0 := by omega
    have hc : CounterexampleAt n := ⟨hn, fun p hp1 hp2 => hno p hp1 (by nlinarith)⟩
    refine ⟨fun _ => ⟨1, ?_⟩, fun hnc => absurd hc hnc⟩
    simp only [Function.iterate_one, step_candTop, hc0, if_true]
    congr 1; cases r; simp_all; try omega
  | succ fuel ih =>
    intro r hf ⟨h1, h2, hd, hr, hs, hlo, hno⟩
    by_cases hc0 : r.cnt = 0
    · have hc : CounterexampleAt n := ⟨hn, fun p hp1 hp2 => hno p hp1 (by nlinarith)⟩
      refine ⟨fun _ => ⟨1, ?_⟩, fun hnc => absurd hc hnc⟩
      simp only [Function.iterate_one, step_candTop, hc0, if_true]
      congr 1; cases r; simp_all; try omega
    · set r1 : Regs := { r with cnt := r.cnt - 1, w := r.w + 1, r := r.r + r.t + 1, d := r.d + r.t, t := 0 } with hr1
      have hstep : step ⟨.candTop, r⟩ = ⟨.divTop, r1⟩ := by simp [step_candTop, hc0, hr1]
      have hP2 : 2 ≤ (r.t + 1) := by have := Nat.mul_le_mul hn hn; omega
      have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
      have hinv1 : DInv (r.t + 1) r1 := by
        refine ⟨by simp only [hr1]; omega, fun h0 => by simp only [hr1] at h0 ⊢; omega, by simp only [hr1]; exact hs,
          by simp only [hr1]; omega, fun e he heP _ => ?_⟩
        simp only [hr1] at he; omega
      obtain ⟨d1, d2⟩ := div_run (r.t + 1) hP2 r1.d r1 (le_refl _) hinv1
      by_cases hpr : (r.t + 1).Prime
      · -- a prime: the round ends here
        have hnc : ¬ CounterexampleAt n := by
          rintro ⟨_, h⟩
          exact h (r.t + 1) (by omega) (by omega) hpr
        refine ⟨fun hc => absurd hc hnc, fun _ => ⟨_, ?_, (Reaches.one _).trans (hstep ▸ d1 hpr)⟩⟩
        refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> simp only [hr1] <;> omega
      · -- composite: next candidate
        have hinv2 : CInv n { r1 with t := r.t + 1, r := 0, s := 0, d := 0 } := by
          refine ⟨by simp only [hr1]; omega, by simp only [hr1]; omega, rfl, rfl, rfl, by simp only [hr1]; omega,
            fun p hp1 hp2 => ?_⟩
          simp only [hr1] at hp2
          rcases Nat.lt_or_ge p (r.t + 1) with hl | hl
          · exact hno p hp1 (by omega)
          · have : p = (r.t + 1) := by omega
            rw [this]; exact hpr
        obtain ⟨ih1, ih2⟩ := ih _ (by simp only [hr1]; omega) hinv2
        refine ⟨fun hc => ?_, fun hnc => ?_⟩
        · have := ih1 hc
          have e : ({ { r1 with t := r.t + 1, r := 0, s := 0, d := 0 } with cnt := 0, t := n * n + 2 * n, w := 2 * n } : Regs)
              = { r with cnt := 0, t := n * n + 2 * n, w := 2 * n } := by
            simp only [hr1]; cases r; simp_all
          rw [e] at this
          exact ((Reaches.one _).trans (hstep ▸ d2 hpr)).trans this
        · obtain ⟨r', hinv', hr'⟩ := ih2 hnc
          exact ⟨r', hinv', ((Reaches.one _).trans (hstep ▸ d2 hpr)).trans hr'⟩

/-! ## Rounds -/

theorem start_inv : RInv 0 start.r := by simp [RInv, start]

theorem round (n : ℕ) (r : Regs) (hinv : RInv n r) :
    (CounterexampleAt (n + 1) → ∃ r', Reaches ⟨.roundStart, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt (n + 1) → ∃ r', RInv (n + 1) r' ∧ Reaches ⟨.roundStart, r⟩ ⟨.roundStart, r'⟩) := by
  obtain ⟨h1, h2, hd, hr, hs⟩ := hinv
  set r1 : Regs := { r with t := r.t + r.cnt + 1, cnt := r.w + r.cnt + 2, w := 0 } with hr1
  have hstep : step ⟨.roundStart, r⟩ = ⟨.candTop, r1⟩ := step_roundStart r
  have hinv1 : CInv (n + 1) r1 := by
    refine ⟨by simp only [hr1]; nlinarith, by simp only [hr1]; omega, hd, hr, hs, by simp only [hr1]; nlinarith,
      fun p hp1 hp2 => ?_⟩
    simp only [hr1] at hp2
    exfalso; nlinarith
  obtain ⟨c1, c2⟩ := cand_run (n + 1) (by omega) r1.cnt r1 (le_refl _) hinv1
  refine ⟨fun hc => ⟨_, (Reaches.one _).trans (hstep ▸ c1 hc)⟩, fun hnc => ?_⟩
  obtain ⟨r', hinv', hr'⟩ := c2 hnc
  exact ⟨r', hinv', (Reaches.one _).trans (hstep ▸ hr')⟩

/-! ## The main theorem -/

theorem halted_absorbing (r : Regs) (m : ℕ) : step^[m] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [run, hm, hs]⟩

theorem reach_round_steps (j : ℕ) (hno : ∀ i, 1 ≤ i → i ≤ j → ¬ CounterexampleAt i) :
    ∃ r a, RInv j r ∧ j ≤ a ∧ step^[a] start = ⟨.roundStart, r⟩ := by
  induction j with
  | zero => exact ⟨start.r, 0, start_inv, le_refl _, rfl⟩
  | succ j ih =>
    obtain ⟨r, a, hinv, hja, ha⟩ := ih (fun i h1 h2 => hno i h1 (by omega))
    obtain ⟨r', hinv', ⟨b, hb⟩⟩ := (round j r hinv).2 (hno (j + 1) (by omega) (le_refl _))
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · exfalso
        simp only [Function.iterate_zero, id_eq, State.mk.injEq, true_and] at hb
        subst hb
        obtain ⟨_, h2, _⟩ := hinv
        obtain ⟨_, h2', _⟩ := hinv'
        omega
      · exact h
    refine ⟨r', b + a, hinv', by omega, ?_⟩
    rw [Function.iterate_add_apply, ha, hb]

theorem counterexample_of_halts (h : halts) : ∃ n, CounterexampleAt n := by
  by_contra hno
  push_neg at hno
  obtain ⟨i, hi⟩ := h
  obtain ⟨r, a, _, hia, ha⟩ := reach_round_steps i (fun k _ _ => hno k)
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
    obtain ⟨r, a, hinv, _, ha⟩ := reach_round_steps (n₀ - 1) (fun i _ hi => hmin i (by omega))
    have e : n₀ - 1 + 1 = n₀ := by omega
    obtain ⟨r', hr'⟩ := (round (n₀ - 1) r hinv).1 (e ▸ hc)
    have hreach : Reaches start ⟨.roundStart, r⟩ := ⟨a, ha⟩
    exact halts_of_reaches (hreach.trans hr') rfl

end Program

end BBRank.Legendre97
