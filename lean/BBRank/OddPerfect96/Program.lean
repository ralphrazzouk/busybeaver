import Mathlib.Tactic
import BBRank.OddPerfect.Program

/-!
# The 96-state odd-perfect search: divisors counted down through `d`, flag-free modulus

The 121/116 machines walk the divisors `d = 1 … n − 1` with a counter `c` and decide `d ∣ n` by a
subtraction loop with an underflow flag. This program has five registers `n sm d r s` and walks the
divisors *down*: at `divTop`, `d = D` is the next divisor to test and `sm` already holds the divisors
of `n` in `(D, n)`. The modulus runs with the pair `(d, s)` summing to `D − 1` (the loop's own
decrement of `r` is the D-th unit): a subtraction moves `d` into `s`; the next iteration moves it
back first. On exact exhaustion of `r` the machine adds `s + 1 = D` to `sm` and restores `d := s`;
on underflow it restores `d := d + s` and leaves. The final comparison `sm = n` is the same
flag-free subtraction on `(n, s)`, after which `n` is rebuilt from `s` and `d := n + 1` is the first
divisor of the next round `n + 2`. The steps below are exactly the machine's register effects, so
the refinement's representation relation is register equality.
-/

namespace BBRank.OddPerfect96

open BBRank.OddPerfect (properSum Perfect NoOddPerfect CounterexampleAt noOddPerfect_iff
  perfect_iff_natPerfect noOddPerfect_iff_natPerfect)

namespace Program

structure Regs where
  n : ℕ
  sm : ℕ
  d : ℕ
  r : ℕ
  s : ℕ
  deriving Repr, DecidableEq

inductive Loc | divTop | modTop | final | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

/-- `n = 1`, no divisors to test. -/
def start : State := ⟨.divTop, ⟨1, 0, 0, 0, 0⟩⟩

def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .divTop, r =>
    if r.d = 0 then ⟨.final, r⟩ else ⟨.modTop, { r with d := r.d - 1, r := r.r + r.n }⟩
  | .modTop, r =>
    if r.r = 0 then ⟨.divTop, { r with d := r.d + r.s, sm := r.sm + r.s + 1, s := 0 }⟩
    else if r.r - 1 < r.d + r.s then ⟨.divTop, { r with r := 0, d := r.d + r.s, s := 0 }⟩
    else ⟨.modTop, { r with r := r.r - 1 - (r.d + r.s), d := 0, s := r.d + r.s }⟩
  | .final, r =>
    if r.sm = r.n then ⟨.halted, r⟩
    else ⟨.divTop, { r with n := r.n + 2, d := r.n + 1, sm := 0, s := 0 }⟩

def run (i : ℕ) : State := step^[i] start
def halts : Prop := ∃ i, (run i).loc = .halted

def Reaches (s s' : State) : Prop := ∃ n, step^[n] s = s'
theorem Reaches.refl (s : State) : Reaches s s := ⟨0, rfl⟩
theorem Reaches.one (s : State) : Reaches s (step s) := ⟨1, rfl⟩
theorem Reaches.trans {a b c : State} (h1 : Reaches a b) (h2 : Reaches b c) : Reaches a c := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k + m, Function.iterate_add_apply _ _ _ _⟩

theorem step_divTop (r : Regs) : step ⟨.divTop, r⟩ =
    if r.d = 0 then ⟨.final, r⟩ else ⟨.modTop, { r with d := r.d - 1, r := r.r + r.n }⟩ := rfl
theorem step_modTop (r : Regs) : step ⟨.modTop, r⟩ =
    if r.r = 0 then ⟨.divTop, { r with d := r.d + r.s, sm := r.sm + r.s + 1, s := 0 }⟩
    else if r.r - 1 < r.d + r.s then ⟨.divTop, { r with r := 0, d := r.d + r.s, s := 0 }⟩
    else ⟨.modTop, { r with r := r.r - 1 - (r.d + r.s), d := 0, s := r.d + r.s }⟩ := rfl
theorem step_final (r : Regs) : step ⟨.final, r⟩ =
    if r.sm = r.n then ⟨.halted, r⟩
    else ⟨.divTop, { r with n := r.n + 2, d := r.n + 1, sm := 0, s := 0 }⟩ := rfl

/-! ## The mod loop decides `D ∣ n` -/

/-- From `modTop` with `d + s + 1 = D` and (`r ≠ 0` or `d = 0`, which the loop maintains): reaches
`divTop` with `d = D − 1`, `s = r = 0`, `sm` increased by `D` iff `D ∣ r`. -/
theorem mod_run (D : ℕ) : ∀ (fuel : ℕ) (r : Regs), r.d + r.s + 1 = D → (r.r ≠ 0 ∨ r.d = 0) →
    r.r ≤ fuel →
    ∃ r', r'.n = r.n ∧ r'.d = D - 1 ∧ r'.s = 0 ∧ r'.r = 0 ∧
      r'.sm = (if D ∣ r.r then r.sm + D else r.sm) ∧ Reaches ⟨.modTop, r⟩ ⟨.divTop, r'⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hD hnz hr
    have hr0 : r.r = 0 := by omega
    have hd0 : r.d = 0 := by omega
    refine ⟨{ r with d := r.d + r.s, sm := r.sm + r.s + 1, s := 0 }, rfl, by simp; omega, rfl, hr0, ?_,
      ⟨1, by simp [step_modTop, hr0]⟩⟩
    simp [hr0]; omega
  | succ fuel ih =>
    intro r hD hnz hr
    by_cases hr0 : r.r = 0
    · have hd0 : r.d = 0 := by omega
      refine ⟨{ r with d := r.d + r.s, sm := r.sm + r.s + 1, s := 0 }, rfl, by simp; omega, rfl, hr0, ?_,
        ⟨1, by simp [step_modTop, hr0]⟩⟩
      simp [hr0]; omega
    · by_cases hlt : r.r - 1 < r.d + r.s
      · have hnd : ¬ D ∣ r.r := by
          rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk; exact hr0 hk
          · have : D ≤ r.r := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
            omega
        refine ⟨{ r with r := 0, d := r.d + r.s, s := 0 }, rfl, by simp; omega, rfl, rfl, by simp [hnd],
          ⟨1, by simp [step_modTop, hr0, hlt]⟩⟩
      · push_neg at hlt
        set r2 : Regs := { r with r := r.r - 1 - (r.d + r.s), d := 0, s := r.d + r.s } with hr2
        have hstep : step ⟨.modTop, r⟩ = ⟨.modTop, r2⟩ := by
          simp [step_modTop, hr0, not_lt.mpr hlt, hr2]
        have hDr : D ≤ r.r := by omega
        have hdvd : D ∣ r.r ↔ D ∣ r2.r := by
          have e : r2.r = r.r - D := by simp only [hr2]; omega
          rw [e]
          constructor
          · intro h; exact Nat.dvd_sub' h (dvd_refl D)
          · intro h; have := Nat.dvd_add h (dvd_refl D); rwa [Nat.sub_add_cancel hDr] at this
        obtain ⟨r', a, b, c, e, f, hr'⟩ := ih r2 (by simp only [hr2]; omega) (Or.inr rfl)
          (by simp only [hr2]; omega)
        refine ⟨r', a, b, c, e, ?_, (Reaches.one _).trans (hstep ▸ hr')⟩
        rw [f]
        have hsm : r2.sm = r.sm := rfl
        rw [hsm]
        by_cases h : D ∣ r.r
        · rw [if_pos h, if_pos (hdvd.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hdvd.mpr h'))]

/-! ## The divisor loop, counting down, computes the proper-divisor sum -/

open BBRank.OddPerfect.Program (partialSum partialSum_eq_properSum) in
/-- The divisors of `n` in `(D, n)`. -/
def upperSum (n D : ℕ) : ℕ := ∑ e in (Finset.Ico (D + 1) n).filter (· ∣ n), e

theorem upperSum_zero (n : ℕ) (hn : 1 ≤ n) : upperSum n 0 = properSum n := by
  rw [← BBRank.OddPerfect.Program.partialSum_eq_properSum n hn]
  rfl

theorem upperSum_pred (n D : ℕ) (hD : 1 ≤ D) (hDn : D < n) :
    upperSum n (D - 1) = if D ∣ n then upperSum n D + D else upperSum n D := by
  unfold upperSum
  rw [Finset.sum_filter, Finset.sum_filter, show D - 1 + 1 = D by omega,
    Finset.sum_eq_sum_Ico_succ_bot hDn]
  split_ifs <;> simp_all [add_comm]

/-- Invariant at `divTop`: `d ≤ n − 1`, `s = r = 0`, `sm = upperSum n d`. -/
def DInv (n : ℕ) (r : Regs) : Prop :=
  r.n = n ∧ r.d < n ∧ r.s = 0 ∧ r.r = 0 ∧ r.sm = upperSum n r.d

theorem div_run (n : ℕ) (hn : 1 ≤ n) : ∀ (fuel : ℕ) (r : Regs), r.d ≤ fuel → DInv n r →
    ∃ r', r'.n = n ∧ r'.sm = properSum n ∧ r'.d = 0 ∧ r'.s = 0 ∧ r'.r = 0 ∧
      Reaches ⟨.divTop, r⟩ ⟨.final, r'⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hf ⟨hrn, hdn, hs, hr, hsm⟩
    have hd0 : r.d = 0 := by omega
    refine ⟨r, hrn, ?_, hd0, hs, hr, ⟨1, by simp [step_divTop, hd0]⟩⟩
    rw [hsm, hd0, upperSum_zero n hn]
  | succ fuel ih =>
    intro r hf ⟨hrn, hdn, hs, hr, hsm⟩
    by_cases hd0 : r.d = 0
    · refine ⟨r, hrn, ?_, hd0, hs, hr, ⟨1, by simp [step_divTop, hd0]⟩⟩
      rw [hsm, hd0, upperSum_zero n hn]
    · set r1 : Regs := { r with d := r.d - 1, r := r.r + r.n } with hr1
      have hstep : step ⟨.divTop, r⟩ = ⟨.modTop, r1⟩ := by simp [step_divTop, hd0, hr1]
      obtain ⟨r2, a, b, c, e, f, hr2⟩ := mod_run r.d r1.r r1 (by simp only [hr1]; omega)
        (Or.inl (by simp only [hr1]; omega)) (le_refl _)
      have hr1r : r1.r = n := by simp only [hr1]; omega
      have hinv2 : DInv n r2 := by
        refine ⟨by rw [a, hr1]; exact hrn, by omega, c, e, ?_⟩
        rw [f, b, hr1r, upperSum_pred n r.d (by omega) hdn]
        have : r1.sm = r.sm := rfl
        rw [this, hsm]
      obtain ⟨r', h1, h2, h3, h4, h5, hr'⟩ := ih r2 (by omega) hinv2
      exact ⟨r', h1, h2, h3, h4, h5, ((Reaches.one _).trans (hstep ▸ hr2)).trans hr'⟩

/-! ## Rounds -/

/-- At the round's `divTop`: `n` odd, `d = n − 1`, `sm = 0`, scratch clear. -/
def RInv (r : Regs) : Prop := Odd r.n ∧ r.d + 1 = r.n ∧ r.sm = 0 ∧ r.s = 0 ∧ r.r = 0

theorem start_inv : RInv start.r := by simp [RInv, start]

theorem upperSum_top (n : ℕ) (hn : 1 ≤ n) : upperSum n (n - 1) = 0 := by
  unfold upperSum
  rw [show n - 1 + 1 = n by omega]
  simp

theorem round (r : Regs) (hinv : RInv r) :
    (CounterexampleAt r.n → ∃ r', Reaches ⟨.divTop, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt r.n → ∃ r', RInv r' ∧ r'.n = r.n + 2 ∧
      Reaches ⟨.divTop, r⟩ ⟨.divTop, r'⟩) := by
  obtain ⟨hodd, hd, hsm, hs, hr⟩ := hinv
  have hn1 : 1 ≤ r.n := hodd.pos
  have hinv1 : DInv r.n r := ⟨rfl, by omega, hs, hr, by rw [hsm, show r.d = r.n - 1 by omega, upperSum_top r.n hn1]⟩
  obtain ⟨r', hn', hsm', hd', hs', hr', hreach⟩ := div_run r.n hn1 _ _ (le_refl _) hinv1
  have hstep2 : step ⟨.final, r'⟩ =
      if r'.sm = r'.n then ⟨.halted, r'⟩
      else ⟨.divTop, { r' with n := r'.n + 2, d := r'.n + 1, sm := 0, s := 0 }⟩ := step_final r'
  have hperf : r'.sm = r'.n ↔ Perfect r.n := by rw [hsm', hn']; rfl
  refine ⟨fun ⟨_, hp⟩ => ?_, fun hno => ?_⟩
  · refine ⟨r', hreach.trans ⟨1, ?_⟩⟩
    simp only [Function.iterate_one, hstep2, if_pos (hperf.mpr hp)]
  · have hne : r'.sm ≠ r'.n := fun h => hno ⟨hodd, hperf.mp h⟩
    refine ⟨{ r' with n := r'.n + 2, d := r'.n + 1, sm := 0, s := 0 }, ⟨?_, by simp, rfl, rfl, hr'⟩,
      by simp [hn'], ?_⟩
    · show Odd (r'.n + 2)
      rw [hn']; exact hodd.add_even (by decide)
    · refine hreach.trans ⟨1, ?_⟩
      simp only [Function.iterate_one, hstep2, if_neg hne]

/-! ## The main theorem -/

theorem halted_absorbing (r : Regs) (m : ℕ) : step^[m] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [run, hm, hs]⟩

theorem reach_round_steps (j : ℕ) (hno : ∀ i, i < j → ¬ CounterexampleAt (2 * i + 1)) :
    ∃ r a, RInv r ∧ r.n = 2 * j + 1 ∧ j ≤ a ∧ step^[a] start = ⟨.divTop, r⟩ := by
  induction j with
  | zero => exact ⟨start.r, 0, start_inv, rfl, le_refl _, rfl⟩
  | succ j ih =>
    obtain ⟨r, a, hinv, hn, hja, ha⟩ := ih (fun i hi => hno i (by omega))
    have hno' : ¬ CounterexampleAt r.n := by rw [hn]; exact hno j (by omega)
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
  obtain ⟨r, a, _, _, hia, ha⟩ := reach_round_steps i (fun k _ => hno _)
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
    have hex : ∃ j, CounterexampleAt (2 * j + 1) := by
      obtain ⟨k, hk⟩ := hn.1
      exact ⟨k, by rw [← hk]; exact hn⟩
    set j₀ := Nat.find hex with hj₀
    have hc : CounterexampleAt (2 * j₀ + 1) := Nat.find_spec hex
    have hmin : ∀ i, i < j₀ → ¬ CounterexampleAt (2 * i + 1) := fun i h => Nat.find_min hex h
    obtain ⟨r, a, hinv, hrn, _, ha⟩ := reach_round_steps j₀ hmin
    obtain ⟨r', hr'⟩ := (round r hinv).1 (hrn ▸ hc)
    have hreach : Reaches start ⟨.divTop, r⟩ := ⟨a, ha⟩
    exact halts_of_reaches (hreach.trans hr') rfl

end Program

end BBRank.OddPerfect96
