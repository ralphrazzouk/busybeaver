import BBRank.WeakCollatz43.Boot
import BBRank.WeakCollatz43.Cycle

/-! Halting equivalence for the actual 43-state table. Each fresh round n compares n - 1 iterates and performs one additional, uncompared guard evaluation. -/

namespace BBRank.WeakCollatz43

open Multi State BBRank.WeakCollatz

def HaltsFrom (a : Cfg 43 2) : Prop := ∃ t, steps M43.machine t (some a) = none

def PosReach (a b : Cfg 43 2) : Prop :=
  ∃ t, 0 < t ∧ steps M43.machine t (some a) = some b

theorem positive_of_states {a b : Cfg 43 2} (h : Reach a b) (hne : a.q ≠ b.q) : PosReach a b := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_, ht⟩
  by_contra h
  have hz : t = 0 := by omega
  subst t
  have he : a = b := Option.some.inj ht
  exact hne (congrArg Cfg.q he)

theorem PosReach.trans {a b c : Cfg 43 2} (h : PosReach a b) (h' : Reach b c) : PosReach a c := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨u, hu⟩ := h'
  exact ⟨u + t, by omega, by rw [steps_add, he, hu]⟩

theorem halts_of_reach {a b : Cfg 43 2} (h : Reach a b) (hh : HaltsFrom b) : HaltsFrom a := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := hh
  exact ⟨u + t, by rw [steps_add, ht, hu]⟩

/-- A positive macro strictly reduces any alleged finite halting budget. -/
theorem halt_tail {a b : Cfg 43 2} (h : PosReach a b) {t : ℕ}
    (hh : steps M43.machine t (some a) = none) :
    ∃ s, s < t ∧ steps M43.machine s (some b) = none := by
  obtain ⟨m, hm, he⟩ := h
  have hmt : m < t := by
    by_contra hn
    have ht : t ≤ m := by omega
    have hnone := steps_mono_none M43.machine ht (some a) hh
    rw [he] at hnone
    contradiction
  refine ⟨t - m, by omega, ?_⟩
  have et : t = (t - m) + m := by omega
  rw [et, steps_add, he] at hh
  exact hh

theorem iteration_more_pos (c u n v : ℕ) (hv : 0 < v) (hne : T v ≠ n) :
    PosReach (runCfg (c + 1) u n v) (runCfg c (u + 1) n (T v)) := by
  have h1 := positive_of_states (value_step v hv (ones (n + 1) ++ 0 :: cap (c + 1) u))
    (by change O5 ≠ CI1; decide)
  exact ((h1.trans (count_enter (c + 1) u n (T v))).trans (count_more c u n (T v))).trans
    (compare_ne n (T v) (T_pos hv) hne (cap c (u + 1)))

theorem iteration_zero_pos (u n v : ℕ) (hv : 0 < v) :
    PosReach (runCfg 0 u n v) (runCfg (u + 1) 0 (n + 1) (n + 1)) := by
  have h1 := positive_of_states (value_step v hv (ones (n + 1) ++ 0 :: cap 0 u))
    (by change O5 ≠ CI1; decide)
  exact (h1.trans (count_enter 0 u n (T v))).trans (next_round u n (T v))

/-- Weak Collatz excludes every positive-time return through n ≥ 3. -/
theorem no_return (hw : WeakCollatz) (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (hk : 1 ≤ k) : T^[k] n ≠ n := by
  intro he
  obtain ⟨j, hj, hc⟩ := T_iterate_eq_C_iterate n k
  have hC : C^[j] n = n := hc.symm.trans he
  rcases hw n j (by omega) (by omega) hC with h1 | h2 | h4
  · omega
  · omega
  · subst n
    rcases T_orbit_four k hk with h | h <;> omega

/-- Soundness uses strictly decreasing machine time, not an orbit-termination hypothesis. -/
theorem no_halt_of_weak (hw : WeakCollatz) :
    ∀ t c u n i, 3 ≤ n → steps M43.machine t (some (runCfg c u n (T^[i] n))) ≠ none := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro c u n i hn hh
    have hv : 0 < T^[i] n := T_iterate_pos (by omega) i
    cases c with
    | zero =>
      obtain ⟨s, hst, hs⟩ := halt_tail (iteration_zero_pos u n (T^[i] n) hv) hh
      exact ih s hst (u + 1) 0 (n + 1) 0 (by omega) hs
    | succ c =>
      have hne : T (T^[i] n) ≠ n := by
        simpa only [Function.iterate_succ_apply'] using no_return hw n hn (i + 1) (by omega)
      obtain ⟨s, hst, hs⟩ := halt_tail (iteration_more_pos c u n (T^[i] n) hv hne) hh
      exact ih s hst c (u + 1) n (i + 1) hn (by simpa only [Function.iterate_succ_apply'] using hs)

/-- j successful comparisons consume j zeros, occupy j cells, and compute exactly j iterates. -/
theorem iteration_prefix (j c u n v : ℕ) (hv : 0 < v) (hj : j ≤ c)
    (hno : ∀ k, 1 ≤ k → k ≤ j → T^[k] v ≠ n) :
    Reach (runCfg c u n v) (runCfg (c - j) (u + j) n (T^[j] v)) := by
  induction j with
  | zero => simpa using Reach.refl (runCfg c u n v)
  | succ j ih =>
    have hp := ih (by omega) (fun k hk hkj => hno k hk (by omega))
    have hvj : 0 < T^[j] v := T_iterate_pos hv j
    have hne : T (T^[j] v) ≠ n := by
      simpa only [Function.iterate_succ_apply'] using hno (j + 1) (by omega) (by omega)
    have hs := iteration_more (c - j - 1) (u + j) n (T^[j] v) hvj hne
    have ec : c - j - 1 + 1 = c - j := by omega
    rw [ec] at hs
    simpa only [Function.iterate_succ_apply', Nat.sub_sub, Nat.add_assoc] using hp.trans hs

/-- Fresh round n compares n - 1 iterates; the additional guard T evaluation is never compared. -/
theorem round_advance (n : ℕ) (hn : 0 < n)
    (hno : ∀ k, 1 ≤ k → k ≤ n - 1 → T^[k] n ≠ n) :
    Reach (runCfg (n - 1) 0 n n) (runCfg n 0 (n + 1) (n + 1)) := by
  have hp := iteration_prefix (n - 1) (n - 1) 0 n n hn (by omega) hno
  have hv : 0 < T^[n - 1] n := T_iterate_pos hn (n - 1)
  have hs := iteration_zero (n - 1) n (T^[n - 1] n) hv
  have en : n - 1 + 1 = n := by omega
  rw [en] at hs
  simp only [Nat.sub_self, Nat.zero_add] at hp
  exact hp.trans hs

/-- Every finite budget either halts on a compared return or forces the next round. -/
theorem round_outcome (c u n v : ℕ) (hv : 0 < v) :
    HaltsFrom (runCfg c u n v) ∨
      Reach (runCfg c u n v) (runCfg (c + u + 1) 0 (n + 1) (n + 1)) := by
  induction c generalizing u v with
  | zero =>
    exact Or.inr (by simpa only [Nat.zero_add] using iteration_zero u n v hv)
  | succ c ih =>
    by_cases hh : T v = n
    · exact Or.inl (iteration_hit c u n v hv hh)
    · have hstep := iteration_more c u n v hv hh
      rcases ih (u + 1) (T v) (T_pos hv) with hhalt | hnext
      · exact Or.inl (halts_of_reach hstep hhalt)
      · exact Or.inr (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep.trans hnext)

/-- Every later fresh round is reached unless an earlier round has halted. -/
theorem round_access (r : ℕ) :
    HaltsFrom (runCfg 2 0 3 3) ∨ Reach (runCfg 2 0 3 3) (runCfg (r + 2) 0 (r + 3) (r + 3)) := by
  induction r with
  | zero => exact Or.inr (Reach.refl _)
  | succ r ih =>
    rcases ih with hhalt | hreach
    · exact Or.inl hhalt
    · rcases round_outcome (r + 2) 0 (r + 3) (r + 3) (by omega) with hhalt | hnext
      · exact Or.inl (halts_of_reach hreach hhalt)
      · exact Or.inr (by simpa only [Nat.add_zero, Nat.add_assoc] using hreach.trans hnext)

/-- A return within c compared steps is detected, including the last available comparison. -/
theorem hit_within (k c u n v : ℕ) (hv : 0 < v) (hk : 1 ≤ k) (hb : k ≤ c) (he : T^[k] v = n) :
    HaltsFrom (runCfg c u n v) := by
  induction k generalizing c u v with
  | zero => omega
  | succ k ih =>
    cases c with
    | zero => omega
    | succ c =>
      by_cases hh : T v = n
      · exact iteration_hit c u n v hv hh
      · cases k with
        | zero => exact False.elim (hh (by simpa using he))
        | succ k =>
          apply halts_of_reach (iteration_more c u n v hv hh)
          exact ih c (u + 1) (T v) (T_pos hv) (by omega) (by omega)
            (by simpa only [Function.iterate_succ_apply] using he)

/-- The strengthened maximum-element witness fits the new comparison schedule. -/
theorem halts_of_short_counterexample (n : ℕ) (h : ShortCounterexampleAt n) : HaltsFrom (runCfg 2 0 3 3) := by
  obtain ⟨hn, k, hk, hkn, he⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  rcases round_access r with hhalt | hreach
  · exact hhalt
  · apply halts_of_reach hreach
    subst n
    exact hit_within k (r + 2) 0 (r + 3) (r + 3) (by omega) hk (by omega) he

/-- The unchanged generated 43-state two-symbol machine halts iff weak Collatz fails. -/
theorem halts_iff_not_weakCollatz : Multi.Halts M43.machine (by decide : 0 < 43) ↔ ¬ WeakCollatz := by
  constructor
  · rintro ⟨t, ht⟩ hw
    rw [nth_cfg_eq_steps] at ht
    have hp : PosReach (Multi.init (by decide : 0 < 43)) (runCfg 2 0 3 3) := ⟨213, by decide, boot⟩
    obtain ⟨s, _, hs⟩ := halt_tail hp ht
    exact no_halt_of_weak hw s 2 0 3 0 (by decide) hs
  · intro hw
    obtain ⟨n, hn⟩ := short_counterexample_of_not_weak hw
    obtain ⟨t, ht⟩ := halts_of_short_counterexample n hn
    refine ⟨t + 213, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, boot, ht]

end BBRank.WeakCollatz43
