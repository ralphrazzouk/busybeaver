import BBLadder.Markov.Round

/-!
# From rounds to the main program theorem

* `ordered_card`: for z ≥ 3, #{(x, y) ∈ [1,z]² : F = 0} = 2 · card (markovPairs z)
  (the map (x, y) ↦ (y, x) pairs solutions off; no fixed points by `no_diag`),
  and for z = 2 it is 1.
* `round`: from `roundStart` with the round invariant the program reaches the next
  `roundStart` or halts, halting iff `CounterexampleAt z`.
* `halts_iff`: the program halts iff some z has a counterexample.
-/

namespace BBLadder.Markov.Program

open BBLadder.Markov.Arith

/-- Solutions with x ≤ y, as pairs in [1, z]². -/
theorem markovPairs_eq (z : ℕ) :
    markovPairs z = (solsFrom z 1).filter fun p => p.1 ≤ p.2 := by
  ext ⟨x, y⟩
  simp only [markovPairs_mem, MarkovTriple, solsFrom, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hx, hxy, hyz, heq⟩
    refine ⟨⟨⟨⟨hx, by omega⟩, ⟨by omega, hyz⟩⟩, ?_⟩, hxy⟩
    exact (hit_iff x y z).mpr heq
  · rintro ⟨⟨⟨⟨hx, _⟩, ⟨_, hyz⟩⟩, hF⟩, hxy⟩
    exact ⟨hx, hxy, hyz, (hit_iff x y z).mp hF⟩

/-- Swapping coordinates is an involution on the solution set. -/
theorem swap_mem (z : ℕ) {p : ℕ × ℕ} (hp : p ∈ solsFrom z 1) : p.swap ∈ solsFrom z 1 := by
  obtain ⟨x, y⟩ := p
  simp only [solsFrom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.swap] at hp ⊢
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hF⟩ := hp
  refine ⟨⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩, ?_⟩
  unfold F at hF ⊢; linarith

theorem ordered_card_ge3 (z : ℕ) (hz : 3 ≤ z) :
    (solsFrom z 1).card = 2 * (markovPairs z).card := by
  classical
  rw [markovPairs_eq]
  -- split solsFrom into x ≤ y and x > y; swap is a bijection between them and there are no x = y
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := solsFrom z 1) (fun p : ℕ × ℕ => p.1 ≤ p.2)
  have hbij : ((solsFrom z 1).filter fun p : ℕ × ℕ => ¬ p.1 ≤ p.2).card
      = ((solsFrom z 1).filter fun p : ℕ × ℕ => p.1 ≤ p.2).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      refine ⟨swap_mem z hp.1, ?_⟩
      obtain ⟨x, y⟩ := p
      simp only [Prod.swap] at *
      omega
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro q hq
      simp only [Finset.mem_filter] at hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [Finset.mem_filter]
      refine ⟨swap_mem z hq.1, ?_⟩
      obtain ⟨x, y⟩ := q
      simp only [Prod.swap] at *
      -- x ≤ y and (x, y) a solution; x = y is excluded by no_diag
      have hne : x ≠ y := by
        rintro rfl
        have hmem := hq.1
        simp only [solsFrom, Finset.mem_filter] at hmem
        exact no_diag x z hz ((hit_iff x x z).mp hmem.2)
      omega
  omega

theorem ordered_card_two : (solsFrom 2 1).card = 1 := by decide

theorem markovPairs_two : (markovPairs 2).card = 1 := by decide

/-- Round invariant. -/
def RInv (z : ℕ) (r : Regs) : Prop := 2 ≤ z ∧ r.z = z ∧ r.d0 = (z - 1) * (z - 2)

theorem step_roundStart (r : Regs) :
    step ⟨.roundStart, r⟩ = ⟨.xTop, { r with b := 0, d := r.d0, v := 3, h := 0 }⟩ := rfl

/-- One round: halts iff there is a counterexample at z, else reaches the next round. -/
theorem round (z : ℕ) (r : Regs) (hinv : RInv z r) :
    (CounterexampleAt z → ∃ r', Reaches ⟨.roundStart, r⟩ ⟨.halted, r'⟩) ∧
    (¬ CounterexampleAt z → ∃ r', RInv (z + 1) r' ∧ Reaches ⟨.roundStart, r⟩ ⟨.roundStart, r'⟩) := by
  obtain ⟨hz, hrz, hrd0⟩ := hinv
  set r1 : Regs := { r with b := 0, d := r.d0, v := 3, h := 0 } with hr1
  have hstep : step ⟨.roundStart, r⟩ = ⟨.xTop, r1⟩ := step_roundStart r
  have hx : XInv z 1 r1 := by
    refine ⟨hz, le_refl _, by omega, hrz, rfl, by simp [hr1], ?_, hrd0, by simp [hr1]⟩
    simp only [hr1, hrd0]
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    push_cast; ring
  have hxl := xloop z (z - 1) 1 r1 (by omega) hx
  have hh1 : r1.h = 0 := rfl
  -- relate the count to CounterexampleAt
  have hcount : (3 ≤ (solsFrom z 1).card) ↔ CounterexampleAt z := by
    unfold CounterexampleAt
    rcases Nat.lt_or_ge z 3 with h3 | h3
    · have : z = 2 := by omega
      subst this
      rw [ordered_card_two, markovPairs_two]
      constructor <;> intro h <;> omega
    · rw [ordered_card_ge3 z h3]
      omega
  constructor
  · intro hc
    have := hxl.1 (by rw [hh1, zero_add]; exact hcount.mpr hc)
    obtain ⟨r', hr'⟩ := this
    exact ⟨r', (Reaches.one _).trans (by rw [hstep]; exact hr')⟩
  · intro hnc
    have hlt : r1.h + (solsFrom z 1).card < 3 := by
      rw [hh1, zero_add]
      by_contra h; push_neg at h; exact hnc (hcount.mp h)
    obtain ⟨r', h1, h2, _, hr'⟩ := hxl.2 hlt
    refine ⟨r', ⟨by omega, h1, ?_⟩, (Reaches.one _).trans (by rw [hstep]; exact hr')⟩
    rw [h2]
    simp only [Nat.add_sub_cancel]
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
    simp only [show k + 2 + 1 - 2 = k + 1 by omega, show k + 2 - 1 = k + 1 by omega]

/-- Chaining rounds: from the start, every z ≥ 2 without an earlier counterexample is
reached at `roundStart` with the round invariant. -/
theorem reach_round (z : ℕ) (hz : 2 ≤ z) (hno : ∀ z', 2 ≤ z' → z' < z → ¬ CounterexampleAt z') :
    ∃ r, RInv z r ∧ Reaches start ⟨.roundStart, r⟩ := by
  induction z with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this
      exact ⟨start.r, ⟨le_refl _, rfl, rfl⟩, Reaches.refl _⟩
    · obtain ⟨r, hinv, hr⟩ := ih h (fun z' h1 h2 => hno z' h1 (by omega))
      obtain ⟨r', hinv', hr'⟩ := (round n r hinv).2 (hno n h (by omega))
      exact ⟨r', hinv', hr.trans hr'⟩

theorem halted_absorbing (r : Regs) (n : ℕ) : step^[n] ⟨.halted, r⟩ = ⟨.halted, r⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, show step ⟨.halted, r⟩ = ⟨.halted, r⟩ from rfl, ih]

theorem halts_of_reaches {s : State} (h : Reaches start s) (hs : s.loc = .halted) : halts := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [run, hn, hs]⟩

/-- No counterexample below 2. -/
theorem no_counterexample_lt2 (z : ℕ) (hz : z < 2) : ¬ CounterexampleAt z := by
  unfold CounterexampleAt
  interval_cases z <;> decide

/-- If the program halts, the halting run passes through a round that halts. -/
theorem counterexample_of_halts (h : halts) : ∃ z, CounterexampleAt z := by
  by_contra hno
  push_neg at hno
  obtain ⟨n, hn⟩ := h
  -- every prefix of the run stays in non-halted states: show by induction that
  -- run i is never halted, using that each round returns to roundStart.
  -- Simpler: the round lemma gives, for each z, a run to roundStart z+1; the halting
  -- step index n is finite, so consider the round reached after n steps.
  have key : ∀ m, ∃ r, RInv (m + 2) r ∧ Reaches start ⟨.roundStart, r⟩ :=
    fun m => reach_round (m + 2) (by omega) (fun z' _ _ => hno z')
  -- The runs to roundStart (m+2) are strictly increasing in length and never halted;
  -- since halted is absorbing, run n = halted would persist, contradicting reaching a
  -- non-halted roundStart later. Formalise via lengths.
  obtain ⟨r, _, ⟨k, hk⟩⟩ := key n
  -- run k = roundStart r, not halted. If k ≥ n then run k is halted (absorbing): contradiction.
  -- If k < n: the roundStart at step k leads (round lemma) to roundStart at k' > k, etc.
  -- We use a strengthened statement: for every m there is k ≥ m with run k non-halted.
  have grow : ∀ m, ∃ k, m ≤ k ∧ (run k).loc ≠ .halted := by
    intro m
    -- iterate rounds m+1 times: each round takes at least one step
    have hlen : ∀ j, ∃ k r, j ≤ k ∧ RInv (j + 2) r ∧ step^[k] start = ⟨.roundStart, r⟩ := by
      intro j
      induction j with
      | zero => exact ⟨0, start.r, le_refl _, ⟨le_refl _, rfl, rfl⟩, rfl⟩
      | succ j ih =>
        obtain ⟨k, r, hjk, hinv, hk⟩ := ih
        obtain ⟨r', hinv', ⟨k', hk'⟩⟩ := (round (j + 2) r hinv).2 (hno _)
        have hk'pos : 1 ≤ k' := by
          rcases Nat.eq_zero_or_pos k' with h0 | h0
          · exfalso
            rw [h0] at hk'
            -- round returns to roundStart with z + 1 ≠ z
            have := congrArg (fun s => s.r.z) hk'
            simp only [Function.iterate_zero, id] at this
            have h1 := hinv.2.1
            have h2 := hinv'.2.1
            omega
          · exact h0
        refine ⟨k' + k, r', by omega, hinv', ?_⟩
        rw [Function.iterate_add_apply, hk, hk']
    obtain ⟨k, r, hjk, _, hk⟩ := hlen m
    exact ⟨k, hjk, by rw [run, hk]; simp⟩
  obtain ⟨k, hnk, hk⟩ := grow n
  apply hk
  have : run k = step^[k - n] (run n) := by
    rw [run, run, ← Function.iterate_add_apply]
    congr 1
    omega
  rw [this]
  obtain ⟨rn, hrn⟩ : ∃ rn, run n = ⟨.halted, rn⟩ := ⟨(run n).r, by rw [← hn]⟩
  rw [hrn, halted_absorbing]

theorem halts_iff' : halts ↔ ∃ z, CounterexampleAt z := by
  constructor
  · exact counterexample_of_halts
  · rintro ⟨z, hz⟩
    -- take the least such z
    classical
    have hex : ∃ z, CounterexampleAt z := ⟨z, hz⟩
    set z₀ := Nat.find hex with hz₀
    have hz₀c : CounterexampleAt z₀ := Nat.find_spec hex
    have hmin : ∀ z', z' < z₀ → ¬ CounterexampleAt z' := fun z' h => Nat.find_min hex h
    have hz₀2 : 2 ≤ z₀ := by
      by_contra h; push_neg at h
      exact no_counterexample_lt2 z₀ h hz₀c
    obtain ⟨r, hinv, hr⟩ := reach_round z₀ hz₀2 (fun z' _ h => hmin z' h)
    obtain ⟨r', hr'⟩ := (round z₀ r hinv).1 hz₀c
    exact halts_of_reaches (hr.trans hr') rfl

end BBLadder.Markov.Program
