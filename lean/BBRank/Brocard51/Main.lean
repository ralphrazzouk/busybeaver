import BBRank.Brocard51.Round

/-! Blank-tape halting equivalence for the actual repaired 51-state, two-symbol machine. -/

namespace BBRank.Brocard51
open Multi Turing
open M51 (machine)
open BBRank.Brocard (BrocardConjecture CounterexampleAt)

/-- Different successive counters give different quotient tapes, even if the payloads are arbitrary. -/
theorem round_ne (n f g : ℕ) : roundCfg n f ≠ roundCfg (n + 1) g := by
  intro h
  have hh := congrArg (fun c : Multi.Cfg 51 2 => c.Tape.left.nth (n + 1)) h
  change (ListBlank.mk (0 :: ones n)).nth (n + 1) =
    (ListBlank.mk (0 :: ones (n + 1))).nth (n + 1) at hh
  simp [ListBlank.nth_mk, List.getI_cons_succ, ← List.getD_default_eq_getI,
    List.getD_eq_getElem?_getD, List.getElem?_replicate, ones] at hh

/-- Reachability between distinct configurations necessarily uses positive time. -/
theorem runs_positive {a b : Multi.Cfg 51 2} (h : Runs a b) (hne : a ≠ b) :
    ∃ m, 0 < m ∧ steps machine m (some a) = some b := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_, hm⟩
  by_contra hn
  have he : m = 0 := by omega
  subst m
  exact hne (Option.some.inj hm)

/-- After i completed nonhalting rounds, the true machine has reached counter i+1 in at least i transitions. This excludes an intermediate halt in any of the symbolic macros. -/
theorem represented (i : ℕ) (hno : ∀ n, 1 ≤ n → n ≤ i → ¬ CounterexampleAt n) :
    ∃ m, i ≤ m ∧ steps machine m (some (Multi.init (by decide : 0 < 51))) =
      some (roundCfg (i + 1) (i + 1).factorial) := by
  induction i with
  | zero =>
    obtain ⟨m, hm⟩ := boot
    exact ⟨m, Nat.zero_le _, hm⟩
  | succ i ih =>
    obtain ⟨m, him, hm⟩ := ih (fun n hn hi => hno n hn (by omega))
    have hround := (factorial_round (i + 1) (by omega)).2 (hno (i + 1) (by omega) (by omega))
    obtain ⟨j, hj, hstep⟩ := runs_positive hround (round_ne (i + 1) (i + 1).factorial (i + 1 + 1).factorial)
    exact ⟨j + m, by omega, by rw [steps_add, hm, hstep]⟩

/-- The original-model 51-state machine halts from blank tape exactly when Brocard's conjecture fails. -/
theorem halts_iff_not_brocard :
    Multi.Halts M51.machine (by decide : 0 < 51) ↔ ¬ BBRank.Brocard.BrocardConjecture := by
  classical
  constructor
  · rintro ⟨N, hN⟩ hc
    have hno : ∀ n, ¬ CounterexampleAt n := by
      rintro n ⟨hn, m, hm⟩
      exact hc n m hn hm
    obtain ⟨m, hNm, hm⟩ := represented N (fun n _ _ => hno n)
    rw [nth_cfg_eq_steps] at hN
    have ha := steps_mono_none machine hNm _ hN
    rw [hm] at ha
    exact Option.some_ne_none _ ha
  · intro hc
    have hex : ∃ n, CounterexampleAt n := by
      by_contra h
      exact hc (BBRank.Brocard.brocard_iff.mpr h)
    let n := Nat.find hex
    have hn : CounterexampleAt n := Nat.find_spec hex
    have hn1 : 1 ≤ n := by have := hn.1; omega
    obtain ⟨m, _, hm⟩ := represented (n - 1) (fun a _ ha => Nat.find_min hex (by omega))
    rw [show n - 1 + 1 = n from by omega] at hm
    obtain ⟨j, hj⟩ := (factorial_round n hn1).1 hn
    refine ⟨j + m, ?_⟩
    rw [nth_cfg_eq_steps, steps_add, hm, hj]

end BBRank.Brocard51
