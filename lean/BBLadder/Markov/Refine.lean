import BBLadder.Core.Determinism
import BBLadder.Markov.Phases73
import BBLadder.Markov.Halts
import BBLadder.Markov.Macros73

/-!
# Refinement: the 73-state machine implements the register program

`Rep b s`: block `b` (leading blank included, head at cell 0) represents program state `s`.
Which registers are meaningful depends on the location: `g` and `w` only at `yTop` (they are
killed on entering `xNext` and rebuilt at `xTop`), and only `z`, `d0` at `roundStart`. The two
subtractions need their operands ordered (`B` left of `G` in the y-loop, `Z` left of `D` in the
x-loop), the hit counter is at most 2, and z ≥ 2.

`simulates`: every program step is matched by a finite machine run between representing
configurations, or by a halting run when the program halts. `halts_iff_program` follows by
determinism, and with `Program.halts_iff'` gives the placement theorem.
-/

namespace BBLadder.Markov.Refine

open Multi M73

theorem n_pos : 0 < M73.n := by decide

/-- The machine state at each program location. -/
def locState : Program.Loc → Fin M73.n
  | .roundStart => ⟨3, by decide⟩
  | .xTop => ⟨13, by decide⟩
  | .yTop => ⟨27, by decide⟩
  | .xNext => ⟨45, by decide⟩
  | .halted => ⟨0, by decide⟩

def cfg (l : Program.Loc) (b : List Sym) : Cfg M73.n M73.k := ⟨locState l, tapeAt b 1⟩

/-- Registers at location `l` are represented by the counts of `b`. -/
def RepAt (l : Program.Loc) (b : List Sym) (r : Program.Regs) : Prop :=
  match l with
  | .roundStart => b.count 7 = 0 ∧ b.count 3 = 0
  | .xTop => b.count 8 = r.h ∧ b.count 5 = r.d ∧ b.count 6 = r.b ∧ b.count 2 = r.v ∧
      b.count 7 = 0 ∧ b.count 3 = 0 ∧ PleftQ 1 5 b ∧ r.h ≤ 2
  | .yTop => b.count 8 = r.h ∧ b.count 5 = r.d ∧ b.count 6 = r.b ∧ b.count 2 = r.v ∧
      b.count 7 = r.g ∧ b.count 3 = r.w ∧ PleftQ 6 7 b ∧ PleftQ 1 5 b ∧ r.h ≤ 2
  | .xNext => b.count 8 = r.h ∧ b.count 5 = r.d ∧ b.count 6 = r.b ∧ b.count 2 = r.v ∧
      PleftQ 1 5 b ∧ r.h ≤ 2
  | .halted => False

/-- Block `b` represents program state `s`. -/
def Rep (b : List Sym) (s : Program.State) : Prop :=
  Good b ∧ b.count 1 = s.r.z ∧ b.count 4 = s.r.d0 ∧ 2 ≤ s.r.z ∧ RepAt s.loc b s.r

theorem count_append_singleton (b : List Sym) (x s : Sym) :
    (b ++ [x]).count s = b.count s + if x = s then 1 else 0 := by
  rw [List.count_append, List.count_singleton']

theorem rep_start : Rep [0, 1, 1] Program.start := by
  refine ⟨⟨⟨rfl, by intro j h1 h2; simp at h2; interval_cases j <;> decide⟩, by decide, by decide, rfl⟩,
    rfl, rfl, le_refl _, ?_⟩
  simp [RepAt, Program.start]

/-- The step relation is matched. -/
theorem simulates (b : List Sym) (s : Program.State) (hrep : Rep b s) (hs : s.loc ≠ .halted) :
    (∃ b', Rep b' (Program.step s) ∧ ReachesM machine (cfg s.loc b) (cfg (Program.step s).loc b')) ∨
    ((Program.step s).loc = .halted ∧ HaltsFrom machine (cfg s.loc b)) := by
  obtain ⟨loc, r⟩ := s
  obtain ⟨hg, hz, hd0, hz2, hloc⟩ := hrep
  simp only at hz hd0 hz2 hloc hs
  cases loc with
  | halted => exact absurd rfl hs
  | roundStart =>
    obtain ⟨h7, h3⟩ := hloc
    obtain ⟨hg', hregs, hr⟩ := roundStart_run b hg
    left
    have hst : Program.step ⟨.roundStart, r⟩ = ⟨.xTop, { r with b := 0, d := r.d0, v := 3, h := 0 }⟩ := rfl
    refine ⟨b.map killRS ++ List.replicate (b.count 4) 5 ++ List.replicate 3 2, ?_, by rw [hst]; exact hr⟩
    rw [hst]
    have e := congrArg (fun r : Program.Regs => (r.z, r.d0, r.h, r.d, r.b, r.v, r.g, r.w)) hregs
    simp only [regs, Prod.mk.injEq] at e
    obtain ⟨e1, e4, e8, e5, e6, e2, e7, e3⟩ := e
    refine ⟨hg', by rw [e1, hz], by rw [e4, hd0], hz2, ?_⟩
    simp only [RepAt]
    refine ⟨by rw [e8], by rw [e5, hd0], by rw [e6], by rw [e2], by rw [e7, h7], by rw [e3, h3], ?_, by omega⟩
    have hnoD : (b.map killRS).count 5 = 0 := count_map_eq_zero killRS 5 (by decide) b
    exact ((PleftQ.of_count_zero hnoD).append_replicate_Q _ (by decide)).append_of_ne _
      (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide)
  | xTop =>
    obtain ⟨h8, h5, h6, h2, h7, h3, hord, hh⟩ := hloc
    obtain ⟨hg', hregs, hr⟩ := xTop_run b hg
    left
    have hst : Program.step ⟨.xTop, r⟩ = ⟨.yTop, { r with b := r.b + 3 * r.z, g := r.d, w := 3 }⟩ := rfl
    refine ⟨b ++ List.replicate (3 * b.count 1) 6 ++ List.replicate (b.count 5) 7 ++ List.replicate 3 3, ?_,
      by rw [hst]; exact hr⟩
    rw [hst]
    have e := congrArg (fun r : Program.Regs => (r.z, r.d0, r.h, r.d, r.b, r.v, r.g, r.w)) hregs
    simp only [regs, Prod.mk.injEq] at e
    obtain ⟨e1, e4, e8, e5, e6, e2, e7, e3⟩ := e
    refine ⟨hg', by rw [e1, hz], by rw [e4, hd0], hz2, ?_⟩
    simp only [RepAt]
    refine ⟨by rw [e8, h8], by rw [e5, h5], by rw [e6, h6, hz], by rw [e2, h2], by rw [e7, h7, h5, zero_add], by rw [e3, h3],
      ?_, ?_, hh⟩
    · have hnoG : (b ++ List.replicate (3 * b.count 1) 6).count 7 = 0 := by
        rw [count_append_replicate_ne _ _ _ _ (by decide), h7]
      exact ((PleftQ.of_count_zero hnoG).append_replicate_Q _ (by decide)).append_of_ne _
        (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide)
    · exact ((hord.append_of_ne _ (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide)).append_of_ne _
        (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide)).append_of_ne _
        (by intro x hx; rw [List.eq_of_mem_replicate hx]; decide)
  | yTop =>
    obtain ⟨h8, h5, h6, h2, h7, h3, hord, hord15, hh⟩ := hloc
    obtain ⟨c1, c2, c3, c4⟩ := yTop_run b hg hord hord15
    by_cases hg0 : r.g = 0
    · have hcount : b.count 7 = 0 := by rw [h7, hg0]
      by_cases hh3 : r.h + 1 = 3
      · right
        have hst : Program.step ⟨.yTop, r⟩ = ⟨.halted, { r with h := 3 }⟩ := by
          rw [Program.step_yTop, if_pos hg0, if_pos hh3]
        exact ⟨by rw [hst], c2 hcount (by omega)⟩
      · left
        have hst : Program.step ⟨.yTop, r⟩ = ⟨.xNext, { r with h := r.h + 1 }⟩ := by
          rw [Program.step_yTop, if_pos hg0, if_neg hh3]
        refine ⟨b ++ [8], ?_, by rw [hst]; exact c1 hcount (by omega)⟩
        rw [hst]
        refine ⟨hg.append_replicate 1 8 (by decide) (by decide), ?_, ?_, hz2, ?_⟩
        · rw [count_append_singleton, if_neg (by decide), add_zero, hz]
        · rw [count_append_singleton, if_neg (by decide), add_zero, hd0]
        · simp only [RepAt]
          refine ⟨by rw [count_append_singleton, if_pos rfl, h8], by rw [count_append_singleton, if_neg (by decide), add_zero, h5],
            by rw [count_append_singleton, if_neg (by decide), add_zero, h6], by rw [count_append_singleton, if_neg (by decide), add_zero, h2],
            hord15.append_of_ne _ (by intro x hx; simp at hx; subst hx; decide), by omega⟩
    · have hpos : 0 < b.count 7 := by rw [h7]; exact Nat.pos_of_ne_zero hg0
      by_cases hlt : r.g + r.w < r.b
      · left
        have hst : Program.step ⟨.yTop, r⟩ = ⟨.xNext, r⟩ := by
          rw [Program.step_yTop, if_neg hg0, if_pos hlt]
        obtain ⟨b', hg', hord', hr, hcnt⟩ := c3 hpos (by rw [h7, h3, h6]; exact hlt)
        refine ⟨b', ?_, by rw [hst]; exact hr⟩
        rw [hst]
        refine ⟨hg', by rw [hcnt 1 (by decide) (by decide), hz], by rw [hcnt 4 (by decide) (by decide), hd0], hz2, ?_⟩
        simp only [RepAt]
        exact ⟨by rw [hcnt 8 (by decide) (by decide), h8], by rw [hcnt 5 (by decide) (by decide), h5],
          by rw [hcnt 6 (by decide) (by decide), h6], by rw [hcnt 2 (by decide) (by decide), h2], hord', hh⟩
      · left
        push_neg at hlt
        have hst : Program.step ⟨.yTop, r⟩ = ⟨.yTop, { r with g := r.g + r.w - r.b, w := r.w + 2 }⟩ := by
          rw [Program.step_yTop, if_neg hg0, if_neg (not_lt.mpr hlt)]
        obtain ⟨b', hg', hord', hord15', hr, hgc, hwc, hcnt⟩ := c4 hpos (by rw [h7, h3, h6]; exact hlt)
        refine ⟨b', ?_, by rw [hst]; exact hr⟩
        rw [hst]
        refine ⟨hg', by rw [hcnt 1 (by decide) (by decide) (by decide), hz],
          by rw [hcnt 4 (by decide) (by decide) (by decide), hd0], hz2, ?_⟩
        simp only [RepAt]
        refine ⟨by rw [hcnt 8 (by decide) (by decide) (by decide), h8], by rw [hcnt 5 (by decide) (by decide) (by decide), h5],
          by rw [hcnt 6 (by decide) (by decide) (by decide), h6], by rw [hcnt 2 (by decide) (by decide) (by decide), h2],
          ?_, by rw [hwc, h3], hord', hord15', hh⟩
        rw [h7, h3, h6] at hgc
        omega
  | xNext =>
    obtain ⟨h8, h5, h6, h2, hord15, hh⟩ := hloc
    obtain ⟨c1, c2⟩ := xNext_run b hg hord15 (by rw [hz]; exact hz2)
    by_cases hend : r.d + r.v < 3 * r.z
    · left
      have hst : Program.step ⟨.xNext, r⟩ = ⟨.roundStart, { r with d := r.d + r.v, z := r.z + 1, d0 := r.d0 + 2 * (r.z + 1) - 4 }⟩ := by
        rw [Program.step_xNext, if_pos hend]
      obtain ⟨b', hg', hr, e1, e4, e7, e3⟩ := c2 (by rw [h5, h2, hz]; exact hend)
      refine ⟨b', ?_, by rw [hst]; exact hr⟩
      rw [hst]
      refine ⟨hg', by rw [e1, hz], ?_, by simp only; omega, ?_⟩
      · simp only; rw [hz] at e4; omega
      · simp only [RepAt]; exact ⟨e7, e3⟩
    · left
      push_neg at hend
      have hst : Program.step ⟨.xNext, r⟩ = ⟨.xTop, { r with d := r.d + r.v - 3 * r.z, v := r.v + 2 }⟩ := by
        rw [Program.step_xNext, if_neg (not_lt.mpr hend)]
      obtain ⟨b', hg', hord', hr, e5, e2, e1, e4, e6, e8, e7, e3⟩ := c1 (by rw [h5, h2, hz]; exact hend)
      refine ⟨b', ?_, by rw [hst]; exact hr⟩
      rw [hst]
      refine ⟨hg', by rw [e1, hz], by rw [e4, hd0], hz2, ?_⟩
      simp only [RepAt]
      refine ⟨by rw [e8, h8], ?_, by rw [e6, h6], by rw [e2, h2], e7, e3, hord', hh⟩
      rw [hz, h5, h2] at e5
      omega

end BBLadder.Markov.Refine

namespace BBLadder.Markov.Refine

open Multi M73

/-! ### From `simulates` to `halts_iff_program` -/

/-- A representing block is a well-formed block of length ≥ 2 (for `tapeAt_inj`). -/
theorem Rep.good {b : List Sym} {s : Program.State} (h : Rep b s) : Good b := h.1

/-- Successive program states have different representing configurations: the location changes,
or (yTop → yTop) the count of W grows. Hence a matching machine run takes at least one step. -/
theorem cfg_ne {b b' : List Sym} {s : Program.State} (h : Rep b s) (h' : Rep b' (Program.step s))
    (hs : s.loc ≠ .halted) (hnh : (Program.step s).loc ≠ .halted) :
    cfg s.loc b ≠ cfg (Program.step s).loc b' := by
  intro heq
  have hq : locState s.loc = locState (Program.step s).loc := by
    have := congrArg (fun c : Cfg M73.n M73.k => c.q) heq
    simpa [cfg] using this
  have ht : tapeAt b 1 = tapeAt b' 1 := by
    have := congrArg (fun c : Cfg M73.n M73.k => c.Tape) heq
    simpa [cfg] using this
  have hbb : b = b' := tapeAt_inj h.good.blk h'.good.blk h.good.len h'.good.len ht
  subst hbb
  obtain ⟨loc, r⟩ := s
  cases loc with
  | halted => exact hs rfl
  | roundStart => simp [locState, Program.step] at hq
  | xTop => simp [locState, Program.step] at hq
  | xNext =>
    by_cases hend : r.d + r.v < 3 * r.z
    · rw [Program.step_xNext, if_pos hend] at hq; simp [locState] at hq
    · rw [Program.step_xNext, if_neg hend] at hq; simp [locState] at hq
  | yTop =>
    -- the only self-loop: w grows by 2 but the block is the same
    by_cases hg0 : r.g = 0
    · by_cases hh3 : r.h + 1 = 3
      · rw [Program.step_yTop, if_pos hg0, if_pos hh3] at hnh; exact hnh rfl
      · rw [Program.step_yTop, if_pos hg0, if_neg hh3] at hq; simp [locState] at hq
    · by_cases hlt : r.g + r.w < r.b
      · rw [Program.step_yTop, if_neg hg0, if_pos hlt] at hq; simp [locState] at hq
      · rw [Program.step_yTop, if_neg hg0, if_neg hlt] at h'
        have h3 := h.2.2.2.2.2.2.2.2.2.1      -- b.count 3 = r.w
        have h3' := h'.2.2.2.2.2.2.2.2.2.1    -- b.count 3 = r.w + 2
        simp only [RepAt] at h3 h3'
        omega

/-- The machine run: after `i` program steps there is a representing configuration at some
machine step `m ≥ i`, as long as the program has not halted. -/
theorem represented (i : ℕ) (hi : ∀ j ≤ i, (Program.run j).loc ≠ .halted) :
    ∃ m b, i ≤ m ∧ Rep b (Program.run i) ∧ steps machine m (some (init n_pos)) = some (cfg (Program.run i).loc b) := by
  induction i with
  | zero =>
    refine ⟨4, [0, 1, 1], by omega, rep_start, ?_⟩
    have := startup
    simpa [cfg, locState, Program.run, Program.start] using this
  | succ i ih =>
    obtain ⟨m, b, hm, hrep, hsteps⟩ := ih (fun j hj => hi j (by omega))
    have hs : (Program.run i).loc ≠ .halted := hi i (by omega)
    have hnh : (Program.run (i + 1)).loc ≠ .halted := hi (i + 1) (le_refl _)
    have hrun : Program.run (i + 1) = Program.step (Program.run i) := by
      simp [Program.run, Function.iterate_succ_apply']
    rcases simulates b _ hrep hs with ⟨b', hrep', ⟨m', hm'⟩⟩ | ⟨hh, _⟩
    · refine ⟨m' + m, b', ?_, by rw [hrun]; exact hrep', ?_⟩
      · -- m' ≥ 1 because the two configurations differ
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · exfalso
          rw [steps_zero] at hm'
          exact cfg_ne hrep (hrun ▸ hrep') hs (hrun ▸ hnh) (Option.some_injective _ hm')
        · omega
      · rw [steps_add, hsteps, hm', hrun]
    · exact absurd (hrun ▸ hh) hnh

theorem halts_iff_program : Halts machine n_pos ↔ Program.halts := by
  constructor
  · -- machine halts ⇒ program halts: otherwise representing configurations exist at arbitrarily
    -- late machine steps, but halting is absorbing
    intro ⟨N, hN⟩
    by_contra hnot
    have hno : ∀ j, (Program.run j).loc ≠ .halted := fun j hj => hnot ⟨j, hj⟩
    obtain ⟨m, b, hm, _, hsteps⟩ := represented N (fun j _ => hno j)
    rw [nth_cfg_eq_steps] at hN
    have := steps_mono_none machine hm _ hN
    rw [hsteps] at this
    exact Option.some_ne_none _ this
  · -- program halts ⇒ machine halts: follow the run to the halting step
    intro ⟨j, hj⟩
    classical
    -- the least halting index
    have hex : ∃ j, (Program.run j).loc = .halted := ⟨j, hj⟩
    set j₀ := Nat.find hex with hj₀
    have hj₀h : (Program.run j₀).loc = .halted := Nat.find_spec hex
    have hmin : ∀ j < j₀, (Program.run j).loc ≠ .halted := fun j h => Nat.find_min hex h
    have hj₀pos : 0 < j₀ := by
      rcases Nat.eq_zero_or_pos j₀ with h0 | h0
      · exfalso; rw [h0] at hj₀h; exact absurd hj₀h (by simp [Program.run, Program.start])
      · exact h0
    obtain ⟨i, hi⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
    rw [hi] at hj₀h hmin
    obtain ⟨m, b, _, hrep, hsteps⟩ := represented i (fun j hj => hmin j (by omega))
    have hrun : Program.run (i + 1) = Program.step (Program.run i) := by
      simp [Program.run, Function.iterate_succ_apply']
    rcases simulates b _ hrep (hmin i (by omega)) with ⟨b', hrep', _⟩ | ⟨_, ⟨m', hm'⟩⟩
    · exfalso
      have := hrep'.2.2.2.2
      rw [← hrun, hj₀h] at this
      exact this
    · refine ⟨m' + m, ?_⟩
      rw [nth_cfg_eq_steps, steps_add, hsteps, hm']

/-- **The 73-state machine halts iff the Markov uniqueness conjecture fails.** -/
theorem halts_iff_counterexample : Halts machine n_pos ↔ ∃ z, CounterexampleAt z :=
  halts_iff_program.trans Program.halts_iff'

theorem halts_iff_not_uniqueness : Halts machine n_pos ↔ ¬ MarkovUniqueness := by
  rw [halts_iff_counterexample, markovUniqueness_iff]
  push_neg
  rfl

end BBLadder.Markov.Refine
