import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors

/-!
# No odd perfect number, and the register program that searches for one

A perfect number equals the sum of its proper divisors. The machine sums the proper divisors of
each odd `n` by trial division (`d ∣ n` iff repeatedly subtracting `d` from `n` leaves exactly
`0`) and halts iff the sum equals `n`. It tests `n = 1, 3, 5, …`; `n = 1` has sum `0` and is
harmless.

The program (`problems/oddperfect/reference.py`, compiled by `oddperfect_tme.py`). Registers
`n sm d c r`; locations at the machine's loop heads:

    roundStart: sm := 0; d := 1; c := n − 1; goto divTop
    divTop:     if c = 0 then goto final
                else c -= 1; r := n; goto modTop
    modTop:     if r = 0 then sm += d; d += 1; goto divTop         (d ∣ n)
                else if r < d then d += 1; goto divTop             (d ∤ n)
                else r -= d; goto modTop
    final:      if sm = n then halt else n += 2; goto roundStart
-/

namespace BBLadder.OddPerfect

/-- The sum of the proper divisors of `n`. -/
def properSum (n : ℕ) : ℕ := ∑ d in (Finset.range n).filter (· ∣ n), d

def Perfect (n : ℕ) : Prop := properSum n = n

def NoOddPerfect : Prop := ∀ n, Odd n → ¬ Perfect n

def CounterexampleAt (n : ℕ) : Prop := Odd n ∧ Perfect n

theorem noOddPerfect_iff : NoOddPerfect ↔ ¬ ∃ n, CounterexampleAt n := by
  unfold NoOddPerfect CounterexampleAt
  push_neg
  rfl

/-- The local sum criterion agrees with mathlib's perfect numbers for positive inputs; odd inputs are always positive. -/
theorem perfect_iff_natPerfect {n : ℕ} (hn : 0 < n) : Perfect n ↔ Nat.Perfect n := by
  rw [Nat.perfect_iff_sum_properDivisors hn]
  unfold Perfect properSum
  rw [Nat.filter_dvd_eq_properDivisors (Nat.ne_of_gt hn)]

theorem noOddPerfect_iff_natPerfect : NoOddPerfect ↔ ∀ n : ℕ, Odd n → ¬ Nat.Perfect n := by
  constructor
  · intro h n hn hp
    exact h n hn ((perfect_iff_natPerfect hn.pos).mpr hp)
  · intro h n hn hp
    exact h n hn ((perfect_iff_natPerfect hn.pos).mp hp)

namespace Program

structure Regs where
  n : ℕ
  sm : ℕ
  d : ℕ
  c : ℕ
  r : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | divTop | modTop | final | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

def start : State := ⟨.roundStart, ⟨1, 0, 0, 0, 0⟩⟩

def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r => ⟨.divTop, { r with sm := 0, d := 1, c := r.n - 1 }⟩
  | .divTop, r =>
    if r.c = 0 then ⟨.final, r⟩
    else ⟨.modTop, { r with c := r.c - 1, r := r.n }⟩
  | .modTop, r =>
    if r.r = 0 then ⟨.divTop, { r with sm := r.sm + r.d, d := r.d + 1 }⟩
    else if r.r < r.d then ⟨.divTop, { r with d := r.d + 1 }⟩
    else ⟨.modTop, { r with r := r.r - r.d }⟩
  | .final, r =>
    if r.sm = r.n then ⟨.halted, r⟩ else ⟨.roundStart, { r with n := r.n + 2 }⟩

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
    step ⟨.roundStart, r⟩ = ⟨.divTop, { r with sm := 0, d := 1, c := r.n - 1 }⟩ := rfl
theorem step_divTop (r : Regs) : step ⟨.divTop, r⟩ =
    if r.c = 0 then ⟨.final, r⟩ else ⟨.modTop, { r with c := r.c - 1, r := r.n }⟩ := rfl
theorem step_modTop (r : Regs) : step ⟨.modTop, r⟩ =
    if r.r = 0 then ⟨.divTop, { r with sm := r.sm + r.d, d := r.d + 1 }⟩
    else if r.r < r.d then ⟨.divTop, { r with d := r.d + 1 }⟩
    else ⟨.modTop, { r with r := r.r - r.d }⟩ := rfl
theorem step_final (r : Regs) : step ⟨.final, r⟩ =
    if r.sm = r.n then ⟨.halted, r⟩ else ⟨.roundStart, { r with n := r.n + 2 }⟩ := rfl

/-! ## The mod loop decides `d ∣ n` -/

theorem mod_run (d : ℕ) (hd : 1 ≤ d) : ∀ (fuel : ℕ) (r : Regs), r.d = d → r.r ≤ fuel →
    ∃ r', r'.n = r.n ∧ r'.c = r.c ∧ r'.d = d + 1 ∧
      r'.sm = (if d ∣ r.r then r.sm + d else r.sm) ∧ Reaches ⟨.modTop, r⟩ ⟨.divTop, r'⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hd' hr
    have hr0 : r.r = 0 := by omega
    refine ⟨{ r with sm := r.sm + r.d, d := r.d + 1 }, rfl, rfl, by simp [hd'], ?_, ⟨1, ?_⟩⟩
    · simp [hr0, hd']
    · simp [step_modTop, hr0]
  | succ fuel ih =>
    intro r hd' hr
    by_cases hr0 : r.r = 0
    · refine ⟨{ r with sm := r.sm + r.d, d := r.d + 1 }, rfl, rfl, by simp [hd'], ?_, ⟨1, ?_⟩⟩
      · simp [hr0, hd']
      · simp [step_modTop, hr0]
    · by_cases hlt : r.r < r.d
      · have hnd : ¬ d ∣ r.r := by
          intro h
          obtain ⟨k, hk⟩ := h
          rcases k with _ | k
          · simp at hk; exact hr0 hk
          · rw [hk, hd'] at hlt; nlinarith
        refine ⟨{ r with d := r.d + 1 }, rfl, rfl, by simp [hd'], by simp [hnd], ⟨1, ?_⟩⟩
        simp [step_modTop, hr0, hlt]
      · push_neg at hlt
        have hstep : step ⟨.modTop, r⟩ = ⟨.modTop, { r with r := r.r - r.d }⟩ := by
          simp [step_modTop, hr0, not_lt.mpr hlt]
        have hdvd : d ∣ r.r ↔ d ∣ r.r - r.d := by
          rw [hd'] at hlt ⊢
          constructor
          · intro h; exact (Nat.dvd_sub' h (dvd_refl d))
          · intro h; have := Nat.dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hlt] at this
        obtain ⟨r', a, b, c, e, hr'⟩ := ih { r with r := r.r - r.d } hd' (by simp; omega)
        refine ⟨r', a, b, c, ?_, (Reaches.one _).trans (hstep ▸ hr')⟩
        rw [e]
        simp only
        by_cases h : d ∣ r.r
        · rw [if_pos h, if_pos (hdvd.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hdvd.mpr h'))]

/-! ## The divisor loop computes the proper-divisor sum -/

/-- Partial divisor sum over `[1, d)`. -/
def partialSum (n d : ℕ) : ℕ := ∑ e in (Finset.Ico 1 d).filter (· ∣ n), e

theorem partialSum_succ (n d : ℕ) (hd : 1 ≤ d) :
    partialSum n (d + 1) = if d ∣ n then partialSum n d + d else partialSum n d := by
  unfold partialSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ico_succ_top hd]
  split_ifs <;> simp_all

theorem partialSum_eq_properSum (n : ℕ) (hn : 1 ≤ n) : partialSum n n = properSum n := by
  unfold partialSum properSum
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hd⟩; exact ⟨h, hd⟩
  · rintro ⟨h, hd⟩
    refine ⟨⟨?_, h⟩, hd⟩
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [zero_dvd_iff] at hd; omega
    · exact he

/-- Invariant at `divTop`: `d + c = n`, `d ≥ 1`, `sm = partialSum n d`. -/
def DInv (n : ℕ) (r : Regs) : Prop :=
  r.n = n ∧ r.d + r.c = n ∧ 1 ≤ r.d ∧ r.sm = partialSum n r.d

theorem div_run (n : ℕ) (hn : 1 ≤ n) : ∀ (fuel : ℕ) (r : Regs), r.c ≤ fuel → DInv n r →
    ∃ r', r'.n = n ∧ r'.sm = properSum n ∧ Reaches ⟨.divTop, r⟩ ⟨.final, r'⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hc hinv
    obtain ⟨hrn, hdc, hd1, hsm⟩ := hinv
    have hc0 : r.c = 0 := by omega
    have hd : r.d = n := by omega
    refine ⟨r, hrn, by rw [hsm, hd, partialSum_eq_properSum n hn], ⟨1, by simp [step_divTop, hc0]⟩⟩
  | succ fuel ih =>
    intro r hc hinv
    obtain ⟨hrn, hdc, hd1, hsm⟩ := hinv
    by_cases hc0 : r.c = 0
    · have hd : r.d = n := by omega
      exact ⟨r, hrn, by rw [hsm, hd, partialSum_eq_properSum n hn], ⟨1, by simp [step_divTop, hc0]⟩⟩
    · set r1 : Regs := { r with c := r.c - 1, r := r.n } with hr1
      have hstep : step ⟨.divTop, r⟩ = ⟨.modTop, r1⟩ := by simp [step_divTop, hc0, hr1]
      obtain ⟨r2, a, b, c', e, hr2⟩ := mod_run r.d hd1 r1.r r1 (by simp [hr1]) (le_refl _)
      have hinv2 : DInv n r2 := by
        refine ⟨by rw [a, hr1]; exact hrn, by rw [b, c', hr1]; simp; omega, by omega, ?_⟩
        rw [e, c', partialSum_succ n r.d hd1, hsm]
        simp [hr1, hrn]
      obtain ⟨r', h1, h2, hr'⟩ := ih r2 (by rw [b, hr1]; simp; omega) hinv2
      exact ⟨r', h1, h2, ((Reaches.one _).trans (hstep ▸ hr2)).trans hr'⟩

/-! ## Rounds -/

def RInv (r : Regs) : Prop := Odd r.n

theorem start_inv : RInv start.r := by simp [RInv, start]

theorem round (r : Regs) (hinv : RInv r) :
    (CounterexampleAt r.n → ∃ r', Reaches ⟨.roundStart, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt r.n → ∃ r', RInv r' ∧ r'.n = r.n + 2 ∧
      Reaches ⟨.roundStart, r⟩ ⟨.roundStart, r'⟩) := by
  have hn1 : 1 ≤ r.n := hinv.pos
  have hstep : step ⟨.roundStart, r⟩ = ⟨.divTop, { r with sm := 0, d := 1, c := r.n - 1 }⟩ :=
    step_roundStart r
  have hinv1 : DInv r.n { r with sm := 0, d := 1, c := r.n - 1 } := by
    refine ⟨rfl, by simp; omega, le_refl _, ?_⟩
    simp [partialSum]
  obtain ⟨r', hn', hsm', hr'⟩ := div_run r.n hn1 _ _ (le_refl _) hinv1
  have hstep2 : step ⟨.final, r'⟩ =
      if r'.sm = r'.n then ⟨.halted, r'⟩ else ⟨.roundStart, { r' with n := r'.n + 2 }⟩ :=
    step_final r'
  have hperf : r'.sm = r'.n ↔ Perfect r.n := by rw [hsm', hn']; rfl
  refine ⟨fun ⟨_, hp⟩ => ?_, fun hno => ?_⟩
  · refine ⟨r', ((Reaches.one _).trans (hstep ▸ hr')).trans ⟨1, ?_⟩⟩
    simp only [Function.iterate_one, hstep2, if_pos (hperf.mpr hp)]
  · have hne : r'.sm ≠ r'.n := fun h => hno ⟨hinv, hperf.mp h⟩
    refine ⟨{ r' with n := r'.n + 2 }, ?_, by simp [hn'], ?_⟩
    · show Odd (r'.n + 2)
      rw [hn']; exact hinv.add_even (by decide)
    · refine ((Reaches.one _).trans (hstep ▸ hr')).trans ⟨1, ?_⟩
      simp only [Function.iterate_one, hstep2, if_neg hne]

/-! ## The main theorem -/

theorem halted_absorbing (r : Regs) (m : ℕ) : step^[m] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [run, hm, hs]⟩

/-- Reaching round `j` (with `n = 2j + 1`) takes at least `j` steps. -/
theorem reach_round_steps (j : ℕ) (hno : ∀ i, i < j → ¬ CounterexampleAt (2 * i + 1)) :
    ∃ r a, RInv r ∧ r.n = 2 * j + 1 ∧ j ≤ a ∧ step^[a] start = ⟨.roundStart, r⟩ := by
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
  obtain ⟨r, a, _, _, hia, ha⟩ := reach_round_steps i (fun j _ => hno _)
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
    -- n is odd: n = 2j + 1; take the least such j
    have hex : ∃ j, CounterexampleAt (2 * j + 1) := by
      obtain ⟨k, hk⟩ := hn.1
      exact ⟨k, by rw [← hk]; exact hn⟩
    set j₀ := Nat.find hex with hj₀
    have hc : CounterexampleAt (2 * j₀ + 1) := Nat.find_spec hex
    have hmin : ∀ j, j < j₀ → ¬ CounterexampleAt (2 * j + 1) := fun j h => Nat.find_min hex h
    obtain ⟨r, a, hinv, hrn, _, ha⟩ := reach_round_steps j₀ hmin
    obtain ⟨r', hr'⟩ := (round r hinv).1 (hrn ▸ hc)
    have hreach : Reaches start ⟨.roundStart, r⟩ := ⟨a, ha⟩
    exact halts_of_reaches (hreach.trans hr') rfl

end Program

end BBLadder.OddPerfect
