import BBRank.WeakCollatz51.Boot

/-! The actual hand-built 51-state machine halts on the blank tape iff weak Collatz is false. The argument uses the symbolic macros, the proved 95-step boot, and positive machine-time progress; no halting equivalence is assumed. -/

namespace BBRank.WeakCollatz51

open Multi State BBRank.WeakCollatz

/-- Halting from an arbitrary configuration. -/
def HaltsFrom (a : Cfg 51 2) : Prop := ∃ t, steps M51.machine t (some a) = none

/-- A macro consumes positive machine time. -/
def PosReach (a b : Cfg 51 2) : Prop :=
  ∃ t, 0 < t ∧ steps M51.machine t (some a) = some b

theorem positive_of_states {a b : Cfg 51 2} (h : Reach a b) (hne : a.q ≠ b.q) : PosReach a b := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_, ht⟩
  by_contra h
  have hz : t = 0 := by omega
  subst t
  have he : a = b := Option.some.inj ht
  exact hne (congrArg Cfg.q he)

theorem PosReach.trans {a b c : Cfg 51 2} (h : PosReach a b) (h' : Reach b c) : PosReach a c := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨u, hu⟩ := h'
  exact ⟨u + t, by omega, by rw [steps_add, he, hu]⟩

theorem halts_of_reach {a b : Cfg 51 2} (h : Reach a b) (hh : HaltsFrom b) : HaltsFrom a := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := hh
  exact ⟨u + t, by rw [steps_add, ht, hu]⟩

/-- A positive macro strictly reduces any alleged finite halting budget. -/
theorem halt_tail {a b : Cfg 51 2} (h : PosReach a b) {t : ℕ}
    (hh : steps M51.machine t (some a) = none) :
    ∃ s, s < t ∧ steps M51.machine s (some b) = none := by
  obtain ⟨m, hm, he⟩ := h
  have hmt : m < t := by
    by_contra hn
    have ht : t ≤ m := by omega
    have hnone := steps_mono_none M51.machine ht (some a) hh
    rw [he] at hnone
    contradiction
  refine ⟨t - m, by omega, ?_⟩
  have et : t = (t - m) + m := by omega
  rw [et, steps_add, he] at hh
  exact hh

theorem iteration_more_pos (c n v : ℕ) (hv : 0 < v) (hne : T v ≠ n) :
    PosReach (runCfg (c + 1) n v) (runCfg c n (T v)) := by
  have h1 := positive_of_states (value_step v hv (ones (n + 1) ++ 0 :: ones (c + 1))) (by change D8 ≠ CI1; decide)
  exact (h1.trans (compare_ne n (T v) hne (ones (c + 1)))).trans (count_more c n (T v))

theorem iteration_zero_pos (n v : ℕ) (hv : 0 < v) (hne : T v ≠ n) :
    PosReach (runCfg 0 n v) (runCfg (n + 2) (n + 1) (n + 1)) := by
  have h1 := positive_of_states (value_step v hv (ones (n + 1) ++ 0 :: ones 0)) (by change D8 ≠ CI1; decide)
  exact (h1.trans (compare_ne n (T v) hne (ones 0))).trans (next_round n (T v))

/-- Weak Collatz rules out every positive-length shortcut return through n ≥ 3, not only returns within n steps. -/
theorem no_return (hw : WeakCollatz) (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (hk : 1 ≤ k) : T^[k] n ≠ n := by
  intro he
  obtain ⟨j, hj, hc⟩ := T_iterate_eq_C_iterate n k
  have hC : C^[j] n = n := hc.symm.trans he
  rcases hw n j (by omega) (by omega) hC with h1 | h2 | h4
  · omega
  · omega
  · subst n
    rcases T_orbit_four k hk with h | h <;> omega

/-- Soundness: a finite halting budget contradicts the positive-time symbolic simulation. -/
theorem no_halt_of_weak (hw : WeakCollatz) :
    ∀ t c n i, 3 ≤ n → steps M51.machine t (some (runCfg c n (T^[i] n))) ≠ none := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro c n i hn hh
    have hv : 0 < T^[i] n := T_iterate_pos (by omega) i
    have hne : T (T^[i] n) ≠ n := by
      simpa only [Function.iterate_succ_apply'] using no_return hw n hn (i + 1) (by omega)
    cases c with
    | zero =>
      obtain ⟨s, hst, hs⟩ := halt_tail (iteration_zero_pos n (T^[i] n) hv hne) hh
      exact ih s hst (n + 2) (n + 1) 0 (by omega) hs
    | succ c =>
      obtain ⟨s, hst, hs⟩ := halt_tail (iteration_more_pos c n (T^[i] n) hv hne) hh
      exact ih s hst c n (i + 1) hn (by simpa only [Function.iterate_succ_apply'] using hs)

/-- The exact symbolic prefix invariant: j successful comparisons consume j counter cells and apply T exactly j times. -/
theorem iteration_prefix (j c n v : ℕ) (hv : 0 < v) (hj : j ≤ c)
    (hno : ∀ k, 1 ≤ k → k ≤ j → T^[k] v ≠ n) :
    Reach (runCfg c n v) (runCfg (c - j) n (T^[j] v)) := by
  induction j with
  | zero => simpa using Reach.refl (runCfg c n v)
  | succ j ih =>
    have hp := ih (by omega) (fun k hk hkj => hno k hk (by omega))
    have hvj : 0 < T^[j] v := T_iterate_pos hv j
    have hne : T (T^[j] v) ≠ n := by
      simpa only [Function.iterate_succ_apply'] using hno (j + 1) (by omega) (by omega)
    have hs := iteration_more (c - j - 1) n (T^[j] v) hvj hne
    have ec : c - j - 1 + 1 = c - j := by omega
    rw [ec] at hs
    simpa only [Function.iterate_succ_apply', Nat.sub_sub] using hp.trans hs

/-- A nonhalting round n has n + 1 counter-decrementing T steps, followed by one final T step with an empty counter: n + 2 in total. -/
theorem round_advance (n : ℕ) (hn : 0 < n)
    (hno : ∀ k, 1 ≤ k → k ≤ n + 2 → T^[k] n ≠ n) :
    Reach (runCfg (n + 1) n n) (runCfg (n + 2) (n + 1) (n + 1)) := by
  have hp := iteration_prefix (n + 1) (n + 1) n n hn (by omega)
    (fun k hk hkn => hno k hk (by omega))
  have hv : 0 < T^[n + 1] n := T_iterate_pos hn (n + 1)
  have hne : T (T^[n + 1] n) ≠ n := by
    simpa only [Function.iterate_succ_apply'] using hno (n + 2) (by omega) (by omega)
  obtain ⟨t, _, ht⟩ := iteration_zero_pos n (T^[n + 1] n) hv hne
  rw [Nat.sub_self] at hp
  exact hp.trans ⟨t, ht⟩

/-- A round either halts, or finishes its c + 1 remaining T steps and reaches the next round. -/
theorem round_outcome (c n v : ℕ) (hv : 0 < v) :
    HaltsFrom (runCfg c n v) ∨ Reach (runCfg c n v) (runCfg (n + 2) (n + 1) (n + 1)) := by
  induction c generalizing v with
  | zero =>
    by_cases hh : T v = n
    · exact Or.inl (iteration_hit 0 n v hv hh)
    · obtain ⟨t, _, ht⟩ := iteration_zero_pos n v hv hh
      exact Or.inr ⟨t, ht⟩
  | succ c ih =>
    by_cases hh : T v = n
    · exact Or.inl (iteration_hit (c + 1) n v hv hh)
    · have hstep := iteration_more c n v hv hh
      rcases ih (T v) (T_pos hv) with hhalt | hnext
      · exact Or.inl (halts_of_reach hstep hhalt)
      · exact Or.inr (hstep.trans hnext)

/-- Every later round is reached unless an earlier round has already halted. -/
theorem round_access (r : ℕ) :
    HaltsFrom (runCfg 4 3 3) ∨ Reach (runCfg 4 3 3) (runCfg (r + 4) (r + 3) (r + 3)) := by
  induction r with
  | zero => exact Or.inr (Reach.refl _)
  | succ r ih =>
    rcases ih with hhalt | hreach
    · exact Or.inl hhalt
    · rcases round_outcome (r + 4) (r + 3) (r + 3) (by omega) with hhalt | hnext
      · exact Or.inl (halts_of_reach hreach hhalt)
      · exact Or.inr (by simpa only [Nat.add_assoc] using hreach.trans hnext)

/-- A return within c + 1 steps is detected, regardless of earlier returns. -/
theorem hit_within (k c n v : ℕ) (hv : 0 < v) (hk : 1 ≤ k) (hb : k ≤ c + 1) (he : T^[k] v = n) :
    HaltsFrom (runCfg c n v) := by
  induction k generalizing c v with
  | zero => omega
  | succ k ih =>
    by_cases hh : T v = n
    · exact iteration_hit c n v hv hh
    · cases k with
      | zero => exact False.elim (hh (by simpa using he))
      | succ k =>
        cases c with
        | zero => omega
        | succ c =>
          apply halts_of_reach (iteration_more c n v hv hh)
          exact ih c (T v) (T_pos hv) (by omega) (by omega)
            (by simpa only [Function.iterate_succ_apply] using he)

/-- Completeness from the standard arithmetic counterexample criterion. -/
theorem halts_of_counterexample (n : ℕ) (h : CounterexampleAt n) : HaltsFrom (runCfg 4 3 3) := by
  obtain ⟨hn, k, hk, hkn, he⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  rcases round_access r with hhalt | hreach
  · exact hhalt
  · apply halts_of_reach hreach
    subst n
    exact hit_within k (r + 4) (r + 3) (r + 3) (by omega) hk (by omega) he

/-- **The actual hand-built 51-state two-symbol candidate halts iff weak Collatz fails.** -/
theorem halts_iff_not_weakCollatz : Multi.Halts M51.machine (by decide : 0 < 51) ↔ ¬ WeakCollatz := by
  classical
  constructor
  · rintro ⟨t, ht⟩ hw
    rw [nth_cfg_eq_steps] at ht
    have hp : PosReach (Multi.init (by decide : 0 < 51)) (runCfg 4 3 3) := ⟨95, by decide, boot⟩
    obtain ⟨s, _, hs⟩ := halt_tail hp ht
    exact no_halt_of_weak hw s 4 3 0 (by decide) hs
  · intro hw
    have hex : ∃ n, CounterexampleAt n := by
      by_contra hno
      exact hw (weakCollatz_iff.mpr hno)
    obtain ⟨n, hn⟩ := hex
    obtain ⟨t, ht⟩ := halts_of_counterexample n hn
    refine ⟨t + 95, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, boot, ht]

end BBRank.WeakCollatz51
