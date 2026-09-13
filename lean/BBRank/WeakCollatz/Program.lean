import Mathlib.Tactic
import Mathlib.Dynamics.PeriodicPts

/-!
# The weak Collatz conjecture, and the 101-state search program

The weak Collatz conjecture: the only cycle of `C(v) = v/2` (`v` even), `3v+1` (`v` odd) on the
positive integers is `1 → 4 → 2 → 1`. The compiled machine iterates the shortcut map
`T(v) = v/2` (`v` even), `(3v+1)/2` (`v` odd) and, for `n = 3, 4, 5, …`, runs exactly `n` steps
from `n`, halting when an iterate equals `n`.

Why this is complete (`weakCollatz_iff`): a `C`-cycle other than `{1, 2, 4}` yields a `T`-cycle
other than `{1, 2}` (each `T` step is one or two `C` steps, so the `T`-orbit of a cycle element
stays on the `C`-cycle and is eventually periodic); the `T`-cycle's largest element `m` is at least
its minimal period `p` (its `p` elements are distinct positive integers), `m ≥ 3` (else the cycle is
`{1, 2}` and the `C`-cycle is `{1, 2, 4}`), and `T^p m = m` with `p ≤ m`. Conversely `T^k n = n`
with `n ≥ 3` gives a `C`-cycle through `n`, and `n ∉ {1, 2, 4}` since the `T`-orbit of `4` is
`2, 1, 2, 1, …`.
-/

namespace BBRank.WeakCollatz

/-- The `3x+1` map. -/
def C (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else 3 * v + 1

/-- The shortcut map. -/
def T (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

/-- The statement: every cycle of `C` on the positive integers is the trivial one. -/
def WeakCollatz : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → C^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4

/-- What the machine finds: `T` returns to `n ≥ 3` within `n` steps. -/
def CounterexampleAt (n : ℕ) : Prop := 3 ≤ n ∧ ∃ k, 1 ≤ k ∧ k ≤ n ∧ T^[k] n = n

/-! ## `T` steps are `C` steps -/

theorem T_even {v : ℕ} (h : v % 2 = 0) : T v = C v := by simp [T, C, h]

theorem T_odd {v : ℕ} (h : v % 2 = 1) : T v = C (C v) := by
  have h3 : (3 * v + 1) % 2 = 0 := by omega
  simp [T, C, h, h3]

theorem T_iterate_eq_C_iterate (v : ℕ) : ∀ j, ∃ j', j ≤ j' ∧ T^[j] v = C^[j'] v := by
  intro j
  induction j with
  | zero => exact ⟨0, le_refl _, rfl⟩
  | succ j ih =>
    obtain ⟨j', hj, he⟩ := ih
    rw [Function.iterate_succ_apply', he]
    rcases Nat.mod_two_eq_zero_or_one (C^[j'] v) with h | h
    · exact ⟨j' + 1, by omega, by rw [T_even h, Function.iterate_succ_apply']⟩
    · exact ⟨j' + 2, by omega, by rw [T_odd h, Function.iterate_succ_apply', Function.iterate_succ_apply']⟩

theorem T_pos {v : ℕ} (h : 1 ≤ v) : 1 ≤ T v := by
  unfold T; split_ifs <;> omega

theorem T_iterate_pos {v : ℕ} (h : 1 ≤ v) (j : ℕ) : 1 ≤ T^[j] v := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact T_pos ih

/-! ## The trivial cycles -/

theorem T_orbit_four (k : ℕ) (hk : 1 ≤ k) : T^[k] 4 = 1 ∨ T^[k] 4 = 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · right; decide
    · rw [Function.iterate_succ_apply']
      rcases ih hpos with h | h <;> rw [h] <;> decide

theorem C_orbit_trivial (v : ℕ) (hv : v = 1 ∨ v = 2 ∨ v = 4) (k : ℕ) :
    C^[k] v = 1 ∨ C^[k] v = 2 ∨ C^[k] v = 4 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

theorem C_period (n k : ℕ) (hcyc : C^[k] n = n) : ∀ q, C^[k * q] n = n := by
  intro q; induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]

/-- A `C`-cycle that meets `{1, 2}` is the trivial cycle. -/
theorem C_cycle_of_meets_trivial (n k i : ℕ) (hk : 1 ≤ k) (hcyc : C^[k] n = n)
    (hi : C^[i] n = 1 ∨ C^[i] n = 2) : n = 1 ∨ n = 2 ∨ n = 4 := by
  set q := i / k + 1
  have hiq : i ≤ k * q := by
    have h1 := Nat.div_add_mod i k
    have h2 := Nat.mod_lt i hk
    simp only [q]; nlinarith
  have hsplit : C^[k * q] n = C^[k * q - i] (C^[i] n) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hiq]
  rw [C_period n k hcyc q] at hsplit
  have := C_orbit_trivial (C^[i] n) (by rcases hi with h | h <;> simp [h]) (k * q - i)
  rw [← hsplit] at this
  exact this

/-! ## From a `C`-cycle to a `T`-cycle with a large element -/

open Function in
/-- The largest element of a `T`-cycle is at least its minimal period. -/
theorem T_cycle_large (x : ℕ) (hx : 1 ≤ x) (hper : x ∈ periodicPts T) :
    ∃ m, m ∈ (Finset.range (minimalPeriod T x)).image (fun l => T^[l] x) ∧
      minimalPeriod T x ≤ m ∧ (∀ y ∈ (Finset.range (minimalPeriod T x)).image (fun l => T^[l] x), y ≤ m) := by
  set p := minimalPeriod T x with hp
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts hper
  set S := (Finset.range p).image (fun l => T^[l] x) with hS
  have hne : S.Nonempty := ⟨x, by simp only [hS, Finset.mem_image, Finset.mem_range]; exact ⟨0, hp0, rfl⟩⟩
  refine ⟨S.max' hne, Finset.max'_mem S hne, ?_, fun y hy => Finset.le_max' S y hy⟩
  have hcard : S.card = p := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (f := T) (x := x) ha hb hab
  have hsub : S ⊆ Finset.Icc 1 (S.max' hne) := by
    intro y hy
    simp only [Finset.mem_Icc]
    refine ⟨?_, Finset.le_max' S y hy⟩
    simp only [hS, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨l, _, rfl⟩ := hy
    exact T_iterate_pos hx l
  have := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at this
  omega

theorem counterexample_of_cycle (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hcyc : C^[k] n = n)
    (hnt : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) : ∃ m, CounterexampleAt m := by
  have hin : ∀ j, ∃ j', j' < k ∧ T^[j] n = C^[j'] n := by
    intro j
    obtain ⟨j', _, he⟩ := T_iterate_eq_C_iterate n j
    refine ⟨j' % k, Nat.mod_lt _ hk, ?_⟩
    rw [he]
    conv_lhs => rw [← Nat.mod_add_div j' k, Function.iterate_add_apply, C_period n k hcyc]
  have hpig : ∃ a b, a < b ∧ b ≤ k ∧ T^[a] n = T^[b] n := by
    by_contra hno
    push_neg at hno
    have hinj : Set.InjOn (fun j => T^[j] n) (Finset.range (k + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (hno a b h (by omega))
      · exact h
      · exact absurd hab.symm (hno b a h (by omega))
    have hmap : (Finset.range (k + 1)).image (fun j => T^[j] n) ⊆ (Finset.range k).image (fun j => C^[j] n) := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
      obtain ⟨j, _, rfl⟩ := hy
      obtain ⟨j', hj', he⟩ := hin j
      exact ⟨j', hj', he.symm⟩
    have h1 := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
    have h2 := Finset.card_image_le (s := Finset.range k) (f := fun j => C^[j] n)
    rw [Finset.card_range] at h2
    omega
  obtain ⟨a, b, hab, _, heq⟩ := hpig
  set x := T^[a] n with hx
  have hxper : x ∈ Function.periodicPts T := by
    refine ⟨b - a, by omega, ?_⟩
    show T^[b - a] x = x
    rw [hx, ← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, ← heq]
  have hx1 : 1 ≤ x := T_iterate_pos hn a
  obtain ⟨m, hmS, hpm, hmax⟩ := T_cycle_large x hx1 hxper
  simp only [Finset.mem_image, Finset.mem_range] at hmS
  obtain ⟨l, hl, rfl⟩ := hmS
  set p := Function.minimalPeriod T x with hp
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hxper
  have hmper : T^[p] (T^[l] x) = T^[l] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, Function.iterate_minimalPeriod]
  refine ⟨T^[l] x, ?_, p, hp0, hpm, hmper⟩
  by_contra hm3
  push_neg at hm3
  have hx12 : x = 1 ∨ x = 2 := by
    have := hmax x (by simp only [Finset.mem_image, Finset.mem_range]; exact ⟨0, hp0, rfl⟩)
    have := T_iterate_pos hx1 l
    omega
  obtain ⟨a', _, ha'⟩ := T_iterate_eq_C_iterate n a
  rw [hx, ha'] at hx12
  exact hnt (C_cycle_of_meets_trivial n k a' hk hcyc hx12)

theorem cycle_of_counterexample (n : ℕ) (h : CounterexampleAt n) :
    ∃ n' k, 1 ≤ n' ∧ 1 ≤ k ∧ C^[k] n' = n' ∧ ¬ (n' = 1 ∨ n' = 2 ∨ n' = 4) := by
  obtain ⟨hn3, k, hk1, _, hT⟩ := h
  obtain ⟨k', hkk, he⟩ := T_iterate_eq_C_iterate n k
  refine ⟨n, k', by omega, by omega, by rw [← he, hT], ?_⟩
  rintro (rfl | rfl | rfl)
  · omega
  · omega
  · rcases T_orbit_four k hk1 with h4 | h4 <;> rw [hT] at h4 <;> omega

theorem weakCollatz_iff : WeakCollatz ↔ ¬ ∃ n, CounterexampleAt n := by
  constructor
  · rintro hw ⟨n, hn⟩
    obtain ⟨n', k, h1, hk, hc, hnt⟩ := cycle_of_counterexample n hn
    exact hnt (hw n' k h1 hk hc)
  · intro hno n k hn hk hc
    by_contra hnt
    exact hno (counterexample_of_cycle n k hn hk hc hnt)

/-! ## The register program -/

namespace Program

structure Regs where
  n : ℕ
  ck : ℕ
  v : ℕ
  deriving Repr, DecidableEq

inductive Loc | roundStart | loopTop | halted
  deriving Repr, DecidableEq

structure State where
  loc : Loc
  r : Regs
  deriving Repr, DecidableEq

/-- `n = 2` before the first round. -/
def start : State := ⟨.roundStart, ⟨2, 0, 0⟩⟩

/-- `roundStart`: `n += 1; v := n; ck := n`. `loopTop`: if `ck = 0` next round, else `ck −= 1`,
`v := T v`, halt if `v = n`. -/
def step (s : State) : State :=
  match s.loc, s.r with
  | .halted, r => ⟨.halted, r⟩
  | .roundStart, r => ⟨.loopTop, ⟨r.n + 1, r.n + 1, r.n + 1⟩⟩
  | .loopTop, r =>
    if r.ck = 0 then ⟨.roundStart, r⟩
    else if T r.v = r.n then ⟨.halted, { r with ck := r.ck - 1, v := T r.v }⟩
    else ⟨.loopTop, { r with ck := r.ck - 1, v := T r.v }⟩

def run (i : ℕ) : State := step^[i] start
def halts : Prop := ∃ i, (run i).loc = .halted

def Reaches (s s' : State) : Prop := ∃ n, step^[n] s = s'
theorem Reaches.refl (s : State) : Reaches s s := ⟨0, rfl⟩
theorem Reaches.one (s : State) : Reaches s (step s) := ⟨1, rfl⟩
theorem Reaches.trans {a b c : State} (h1 : Reaches a b) (h2 : Reaches b c) : Reaches a c := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k + m, Function.iterate_add_apply _ _ _ _⟩

theorem step_roundStart (r : Regs) : step ⟨.roundStart, r⟩ = ⟨.loopTop, ⟨r.n + 1, r.n + 1, r.n + 1⟩⟩ := rfl
theorem step_loopTop (r : Regs) : step ⟨.loopTop, r⟩ =
    if r.ck = 0 then ⟨.roundStart, r⟩
    else if T r.v = r.n then ⟨.halted, { r with ck := r.ck - 1, v := T r.v }⟩
    else ⟨.loopTop, { r with ck := r.ck - 1, v := T r.v }⟩ := rfl

/-- Invariant at `loopTop` in the round for `n`: `v = T^[j] n` and `ck + j = n`. -/
def LInv (n j : ℕ) (r : Regs) : Prop := r.n = n ∧ r.v = T^[j] n ∧ r.ck + j = n

/-- The loop from `loopTop`: halts iff some `T^[k] n = n` with `j < k ≤ n`, else reaches `roundStart`. -/
theorem loop_run (n : ℕ) : ∀ (fuel j : ℕ) (r : Regs), r.ck ≤ fuel → LInv n j r →
    ((∃ k, j < k ∧ k ≤ n ∧ T^[k] n = n) → ∃ r', Reaches ⟨.loopTop, r⟩ ⟨.halted, r'⟩) ∧
    ((¬ ∃ k, j < k ∧ k ≤ n ∧ T^[k] n = n) → ∃ r', r'.n = n ∧ Reaches ⟨.loopTop, r⟩ ⟨.roundStart, r'⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j r hf ⟨hn, hv, hck⟩
    have hck0 : r.ck = 0 := by omega
    exact ⟨fun ⟨k, hjk, hkn, _⟩ => by omega, fun _ => ⟨r, hn, ⟨1, by simp [step_loopTop, hck0]⟩⟩⟩
  | succ fuel ih =>
    intro j r hf ⟨hn, hv, hck⟩
    by_cases hck0 : r.ck = 0
    · exact ⟨fun ⟨k, hjk, hkn, _⟩ => by omega, fun _ => ⟨r, hn, ⟨1, by simp [step_loopTop, hck0]⟩⟩⟩
    · have hTv : T r.v = T^[j + 1] n := by rw [hv, Function.iterate_succ_apply']
      by_cases hhit : T r.v = r.n
      · have hk : ∃ k, j < k ∧ k ≤ n ∧ T^[k] n = n := ⟨j + 1, by omega, by omega, by rw [← hTv, hhit, hn]⟩
        exact ⟨fun _ => ⟨{ r with ck := r.ck - 1, v := T r.v }, ⟨1, by simp [step_loopTop, hck0, hhit]⟩⟩, fun hno => absurd hk hno⟩
      · set r2 : Regs := { r with ck := r.ck - 1, v := T r.v } with hr2
        have hstep : step ⟨.loopTop, r⟩ = ⟨.loopTop, r2⟩ := by simp [step_loopTop, hck0, hhit, hr2]
        have hinv2 : LInv n (j + 1) r2 := ⟨hn, by simp only [hr2]; exact hTv, by simp only [hr2]; omega⟩
        obtain ⟨h1, h2⟩ := ih (j + 1) r2 (by simp only [hr2]; omega) hinv2
        refine ⟨fun ⟨k, hjk, hkn, hT⟩ => ?_, fun hno => ?_⟩
        · have hk1 : j + 1 < k := by
            rcases Nat.lt_or_ge (j + 1) k with h | h
            · exact h
            · exfalso; have : k = j + 1 := by omega
              subst this; rw [← hTv] at hT; exact hhit (hT.trans hn.symm)
          obtain ⟨r', hr'⟩ := h1 ⟨k, hk1, hkn, hT⟩
          exact ⟨r', (Reaches.one _).trans (hstep ▸ hr')⟩
        · obtain ⟨r', a, hr'⟩ := h2 (fun ⟨k, hjk, hkn, hT⟩ => hno ⟨k, by omega, hkn, hT⟩)
          exact ⟨r', a, (Reaches.one _).trans (hstep ▸ hr')⟩

/-- One round from `roundStart` with `n = m − 1`: halts iff `CounterexampleAt m`, else the next round. -/
theorem round (r : Regs) (h2 : 2 ≤ r.n) :
    (CounterexampleAt (r.n + 1) → ∃ r', Reaches ⟨.roundStart, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt (r.n + 1) → ∃ r', r'.n = r.n + 1 ∧ Reaches ⟨.roundStart, r⟩ ⟨.roundStart, r'⟩) := by
  have hstep := step_roundStart r
  have hinv : LInv (r.n + 1) 0 ⟨r.n + 1, r.n + 1, r.n + 1⟩ := ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2'⟩ := loop_run (r.n + 1) (r.n + 1) 0 _ (le_refl _) hinv
  constructor
  · rintro ⟨_, k, hk1, hkn, hT⟩
    obtain ⟨r', hr'⟩ := h1 ⟨k, by omega, hkn, hT⟩
    exact ⟨r', (Reaches.one _).trans (hstep ▸ hr')⟩
  · intro hno
    obtain ⟨r', a, hr'⟩ := h2' (fun ⟨k, hjk, hkn, hT⟩ => hno ⟨by omega, k, by omega, hkn, hT⟩)
    exact ⟨r', a, (Reaches.one _).trans (hstep ▸ hr')⟩

/-! ## The main theorem -/

theorem halted_absorbing (r : Regs) (m : ℕ) : step^[m] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [run, hm, hs]⟩

theorem reach_round_steps (j : ℕ) (hno : ∀ m, 3 ≤ m → m ≤ 2 + j → ¬ CounterexampleAt m) :
    ∃ r a, r.n = 2 + j ∧ j ≤ a ∧ step^[a] start = ⟨.roundStart, r⟩ := by
  induction j with
  | zero => exact ⟨start.r, 0, rfl, le_refl _, rfl⟩
  | succ j ih =>
    obtain ⟨r, a, hn, hja, ha⟩ := ih (fun m h3 hm => hno m h3 (by omega))
    obtain ⟨r', hn', ⟨b, hb⟩⟩ := (round r (by omega)).2 (by rw [hn]; exact hno _ (by omega) (by omega))
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · exfalso
        simp only [Function.iterate_zero, id_eq, State.mk.injEq, true_and] at hb
        rw [← hb] at hn'
        omega
      · exact h
    refine ⟨r', b + a, by omega, by omega, ?_⟩
    rw [Function.iterate_add_apply, ha, hb]

theorem counterexample_of_halts (h : halts) : ∃ n, CounterexampleAt n := by
  by_contra hno
  push_neg at hno
  obtain ⟨i, hi⟩ := h
  obtain ⟨r, a, _, hia, ha⟩ := reach_round_steps i (fun m _ _ => hno m)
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
    have h3 : 3 ≤ n₀ := hc.1
    obtain ⟨r, a, hrn, _, ha⟩ := reach_round_steps (n₀ - 3) (fun m _ hm => hmin m (by omega))
    have hrn' : r.n + 1 = n₀ := by omega
    obtain ⟨r', hr'⟩ := (round r (by omega)).1 (hrn' ▸ hc)
    have hreach : Reaches start ⟨.roundStart, r⟩ := ⟨a, ha⟩
    exact halts_of_reaches (hreach.trans hr') rfl

end Program

end BBRank.WeakCollatz
