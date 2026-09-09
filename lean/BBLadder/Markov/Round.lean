import BBLadder.Markov.Loops

/-!
# The x-loop and the round

* `XInv z x r`: registers at the top of the x-loop for x: v = 2x+1, b = 3(x−1)z,
  d = x² − 3xz + z² + 1 (as an integer identity; the register is a natural).
* `xloop`: from `xTop` at x the program reaches the next `roundStart` for z+1 (with
  d0 = z(z−1)), or `halted`, having added `Sols z x` = #{(x₀, y₀) : x ≤ x₀ ≤ z,
  1 ≤ y₀ ≤ z, F(x₀,y₀,z) = 0} to h (halting exactly when h would reach 3).
-/

namespace BBLadder.Markov.Program

open BBLadder.Markov.Arith

/-- Ordered solutions (x₀, y₀) with x ≤ x₀ ≤ z and 1 ≤ y₀ ≤ z. -/
def solsFrom (z x : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc x z) ×ˢ (Finset.Icc 1 z)).filter fun p => F p.1 p.2 z = 0

/-- Solutions with first coordinate exactly x. -/
def solsAt (z x : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc x x) ×ˢ (Finset.Icc 1 z)).filter fun p => F p.1 p.2 z = 0

theorem solsFrom_succ (z x : ℕ) (hxz : x ≤ z) :
    (solsFrom z x).card = (solsAt z x).card + (solsFrom z (x + 1)).card := by
  unfold solsFrom solsAt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · exact Or.inl ⟨⟨⟨h.le, h.ge⟩, h3⟩, h4⟩
      · exact Or.inr ⟨⟨⟨h, h2⟩, h3⟩, h4⟩
    · rintro (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
      · exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
      · exact ⟨⟨⟨by omega, h2⟩, h3⟩, h4⟩
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    omega

open Classical in
/-- For fixed x, at most one y₀ ≤ z solves the equation (F strictly increasing), and
`HasSol z x 1` says there is one. -/
theorem solsAt_card (z x : ℕ) (hz : 2 ≤ z) (hx : 1 ≤ x) :
    (solsAt z x).card = if HasSol z x 1 then 1 else 0 := by
  unfold solsAt
  split_ifs with h
  · obtain ⟨y₀, _, hy₀z, hF⟩ := h
    have hy₀ : 1 ≤ y₀ := by
      by_contra hc; push_neg at hc
      have : y₀ = 0 := by omega
      subst this
      unfold F at hF; push_cast at hF
      nlinarith
    rw [Finset.card_eq_one]
    refine ⟨(x, y₀), ?_⟩
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩
      have hax : a = x := le_antisymm h2 h1
      subst hax
      refine ⟨rfl, ?_⟩
      -- both b and y₀ are zeros of the strictly increasing F(a, ·, z) on [1, z]
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := F_mono (a : ℤ) z (by exact_mod_cast hx) (by exact_mod_cast hz)
          (show (b : ℤ) + 1 ≤ y₀ by exact_mod_cast hlt) (by exact_mod_cast hy₀z)
        have h6 := F_increasing (a : ℤ) b z (by exact_mod_cast hx) (by exact_mod_cast hz)
          (by exact_mod_cast (le_trans (Nat.le_of_lt hlt) hy₀z))
        linarith
      · have := F_mono (a : ℤ) z (by exact_mod_cast hx) (by exact_mod_cast hz)
          (show (y₀ : ℤ) + 1 ≤ b by exact_mod_cast hlt) (by exact_mod_cast h4)
        have h6 := F_increasing (a : ℤ) y₀ z (by exact_mod_cast hx) (by exact_mod_cast hz)
          (by exact_mod_cast (le_trans (Nat.le_of_lt hlt) h4))
        linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨le_refl _, le_refl _⟩, ⟨hy₀, hy₀z⟩⟩, hF⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab hF
    simp only [Finset.mem_product, Finset.mem_Icc] at hab
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hab
    have : a = x := le_antisymm h2 h1
    subst this
    exact h ⟨b, h3, h4, hF⟩

/-- Registers at the top of the x-loop for x. -/
structure XInv (z x : ℕ) (r : Regs) : Prop where
  hz : 2 ≤ z
  hx : 1 ≤ x
  hxz : x ≤ z
  rz : r.z = z
  rv : r.v = 2 * x + 1
  rb : r.b = 3 * (x - 1) * z
  rd : (r.d : ℤ) = x * x - 3 * x * z + z * z + 1
  rd0 : r.d0 = (z - 1) * (z - 2)
  rh : r.h ≤ 2

theorem step_xTop (r : Regs) :
    step ⟨.xTop, r⟩ = ⟨.yTop, { r with b := r.b + 3 * r.z, g := r.d, w := 3 }⟩ := rfl

theorem step_xNext (r : Regs) :
    step ⟨.xNext, r⟩ =
      if r.d + r.v < 3 * r.z then
        ⟨.roundStart, { r with d := r.d + r.v, z := r.z + 1, d0 := r.d0 + 2 * (r.z + 1) - 4 }⟩
      else ⟨.xTop, { r with d := r.d + r.v - 3 * r.z, v := r.v + 2 }⟩ := rfl

/-- d(z) = 1 − z² < 0: the x-loop never reaches x = z. -/
theorem d_z_neg (z : ℤ) (hz : 2 ≤ z) : z * z - 3 * z * z + z * z + 1 < 0 := by nlinarith

/-- Registers at the next round start. -/
def NextRound (z : ℕ) (r r' : Regs) : Prop :=
  r'.z = z + 1 ∧ r'.d0 = z * (z - 1) ∧ r'.h = r.h

theorem xloop (z : ℕ) :
    ∀ n x r, z - x = n → XInv z x r →
      (r.h + (solsFrom z x).card ≥ 3 → ∃ r', Reaches ⟨.xTop, r⟩ ⟨.halted, r'⟩) ∧
      (r.h + (solsFrom z x).card < 3 →
        ∃ r', r'.z = z + 1 ∧ r'.d0 = z * (z - 1) ∧ r'.h = r.h + (solsFrom z x).card ∧
          Reaches ⟨.xTop, r⟩ ⟨.roundStart, r'⟩) := by
  intro n
  induction n with
  | zero =>
    intro x r hn hinv
    exfalso
    have hxz : x = z := by have := hinv.hxz; omega
    subst hxz
    have hneg := d_z_neg (x : ℤ) (by exact_mod_cast hinv.hz)
    have hd : (0 : ℤ) ≤ r.d := by positivity
    rw [hinv.rd] at hd
    linarith
  | succ n ih =>
    intro x r hn hinv
    have hxlt : x < z := by omega
    -- enter the y-loop
    set r1 : Regs := { r with b := r.b + 3 * r.z, g := r.d, w := 3 } with hr1
    have hstep1 : step ⟨.xTop, r⟩ = ⟨.yTop, r1⟩ := step_xTop r
    have hyinv : YInv z x 1 r1 := by
      refine ⟨hinv.hz, hinv.hx, le_refl _, by omega, hinv.rz, ?_, rfl, ?_⟩
      · simp only [hr1, hinv.rb, hinv.rz]
        have hx1 : 1 ≤ x := hinv.hx
        zify [hx1]; ring
      · simp only [hr1, hinv.rd]; unfold F; ring
    have hy := yloop z x hinv.hxz (z - 1) 1 r1 (by omega) hyinv
    have hcard := solsFrom_succ z x hinv.hxz
    have hAt := solsAt_card z x hinv.hz hinv.hx
    -- after the y-loop: registers at xNext
    have hx_next : ∀ r2, SameOuter r1 r2 →
        step ⟨.xNext, r2⟩ =
          if r.d + r.v < 3 * z then
            ⟨.roundStart, { r2 with d := r.d + r.v, z := z + 1, d0 := r.d0 + 2 * (z + 1) - 4 }⟩
          else ⟨.xTop, { r2 with d := r.d + r.v - 3 * z, v := r.v + 2 }⟩ := by
      intro r2 hs
      obtain ⟨s1, s2, s3, s4, s5⟩ := hs
      rw [step_xNext]
      simp only [hr1] at s1 s2 s3 s4 s5
      simp only [s1, s2, s3, s4, hinv.rz]
    -- the continuation from xNext with h = r.h + a
    have hcont : ∀ (a : ℕ) r2, SameOuter r1 r2 → r2.h = r.h + a → r.h + a ≤ 2 →
        (r.h + a + (solsFrom z (x + 1)).card ≥ 3 → ∃ r', Reaches ⟨.xNext, r2⟩ ⟨.halted, r'⟩) ∧
        (r.h + a + (solsFrom z (x + 1)).card < 3 →
          ∃ r', r'.z = z + 1 ∧ r'.d0 = z * (z - 1) ∧ r'.h = r.h + a + (solsFrom z (x + 1)).card ∧
            Reaches ⟨.xNext, r2⟩ ⟨.roundStart, r'⟩) := by
      intro a r2 hs hh hha
      have hst := hx_next r2 hs
      by_cases hend : r.d + r.v < 3 * z
      · -- round end: no more solutions for x' > x
        have hnone : (solsFrom z (x + 1)).card = 0 := by
          unfold solsFrom
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨a', b'⟩ hab hF
          simp only [Finset.mem_product, Finset.mem_Icc] at hab
          obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hab
          -- d(x+1) < 0 but d(a') ≥ 0 at a solution and d antitone
          have hd1 : ((x : ℤ) + 1) * (x + 1) - 3 * (x + 1) * z + z * z + 1 < 0 := by
            have : (r.d : ℤ) + r.v < 3 * z := by exact_mod_cast hend
            rw [hinv.rd, hinv.rv] at this; push_cast at this; linarith
          have hd2 := d_nonneg_of_solution (a' : ℤ) b' z (by exact_mod_cast (le_trans hinv.hx (by omega)))
            (by exact_mod_cast hinv.hz) (by exact_mod_cast h3) (by exact_mod_cast h4) hF
          have hanti := d_antitone (a' : ℤ) (x + 1) z (by push_cast; linarith) (by exact_mod_cast h1) (by exact_mod_cast h2)
          linarith
        rw [hnone]
        simp only [add_zero]
        refine ⟨fun h3 => ?_, fun h3 => ?_⟩
        · exfalso; omega
        · refine ⟨{ r2 with d := r.d + r.v, z := z + 1, d0 := r.d0 + 2 * (z + 1) - 4 }, rfl, ?_, hh,
            ⟨1, by rw [Function.iterate_one, hst, if_pos hend]⟩⟩
          show r.d0 + 2 * (z + 1) - 4 = z * (z - 1)
          rw [hinv.rd0]
          have h2z : 2 ≤ z := hinv.hz
          obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
          simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
          have : (k + 1) * k + 2 * (k + 2 + 1) = (k + 2) * (k + 1) + 4 := by ring
          omega
      · -- continue with x + 1
        push_neg at hend
        set r3 : Regs := { r2 with d := r.d + r.v - 3 * z, v := r.v + 2 } with hr3
        have hst' : step ⟨.xNext, r2⟩ = ⟨.xTop, r3⟩ := by rw [hst, if_neg (not_lt.mpr hend)]
        have hinv3 : XInv z (x + 1) r3 := by
          obtain ⟨s1, s2, s3, s4, s5⟩ := hs
          simp only [hr1] at s1 s2 s3 s4 s5
          refine ⟨hinv.hz, by omega, hxlt, by simp [hr3, s1, hinv.rz], by simp [hr3, hinv.rv]; ring, ?_, ?_, by simp [hr3, s2, hinv.rd0], by simp [hr3, hh]; omega⟩
          · simp only [hr3, s5, hinv.rb, hinv.rz]
            have hx1 : 1 ≤ x := hinv.hx
            zify [hx1, show 1 ≤ x + 1 from by omega]; push_cast; ring
          · simp only [hr3]
            rw [Nat.cast_sub hend]
            push_cast
            rw [hinv.rd, hinv.rv]
            push_cast; ring
        have ih' := ih (x + 1) r3 (by omega) hinv3
        have hh3 : r3.h = r.h + a := by simp [hr3, hh]
        constructor
        · intro h3
          obtain ⟨r', hr'⟩ := ih'.1 (by rw [hh3]; exact h3)
          exact ⟨r', (Reaches.one _).trans (by rw [hst']; exact hr')⟩
        · intro h3
          obtain ⟨r', h1, h2, h4, hr'⟩ := ih'.2 (by rw [hh3]; exact h3)
          exact ⟨r', h1, h2, by rw [h4, hh3], (Reaches.one _).trans (by rw [hst']; exact hr')⟩
    -- combine the y-loop result with the continuation
    constructor
    · intro h3
      by_cases hs : HasSol z x 1
      · have hAt1 : (solsAt z x).card = 1 := by rw [hAt, if_pos hs]
        obtain ⟨hA, hB⟩ := hy.1 hs
        by_cases hh3 : r1.h + 1 = 3
        · obtain ⟨r', hr'⟩ := hA hh3
          exact ⟨r', (Reaches.one _).trans (by rw [hstep1]; exact hr')⟩
        · obtain ⟨r2, hs2, hh2, hr2⟩ := hB hh3
          have hh2' : r2.h = r.h + 1 := hh2
          have hh3' : r.h + 1 ≠ 3 := hh3
          obtain ⟨r', hr'⟩ := (hcont 1 r2 hs2 hh2' (by have := hinv.rh; omega)).1 (by rw [hcard, hAt1] at h3; omega)
          exact ⟨r', (Reaches.one _).trans (by rw [hstep1]; exact hr2.trans hr')⟩
      · have hAt0 : (solsAt z x).card = 0 := by rw [hAt, if_neg hs]
        obtain ⟨r2, hs2, hh2, hr2⟩ := hy.2 hs
        have hh2' : r2.h = r.h + 0 := hh2
        obtain ⟨r', hr'⟩ := (hcont 0 r2 hs2 hh2' (by have := hinv.rh; omega)).1 (by rw [hcard, hAt0] at h3; omega)
        exact ⟨r', (Reaches.one _).trans (by rw [hstep1]; exact hr2.trans hr')⟩
    · intro h3
      by_cases hs : HasSol z x 1
      · have hAt1 : (solsAt z x).card = 1 := by rw [hAt, if_pos hs]
        obtain ⟨hA, hB⟩ := hy.1 hs
        have hh3 : r1.h + 1 ≠ 3 := by
          show r.h + 1 ≠ 3; rw [hcard, hAt1] at h3; omega
        obtain ⟨r2, hs2, hh2, hr2⟩ := hB hh3
        have hh2' : r2.h = r.h + 1 := hh2
        have hh3' : r.h + 1 ≠ 3 := hh3
        obtain ⟨r', h1, h2, h4, hr'⟩ := (hcont 1 r2 hs2 hh2' (by have := hinv.rh; omega)).2 (by rw [hcard, hAt1] at h3; omega)
        exact ⟨r', h1, h2, by rw [hcard, hAt1]; omega, (Reaches.one _).trans (by rw [hstep1]; exact hr2.trans hr')⟩
      · have hAt0 : (solsAt z x).card = 0 := by rw [hAt, if_neg hs]
        obtain ⟨r2, hs2, hh2, hr2⟩ := hy.2 hs
        have hh2' : r2.h = r.h + 0 := hh2
        obtain ⟨r', h1, h2, h4, hr'⟩ := (hcont 0 r2 hs2 hh2' (by have := hinv.rh; omega)).2 (by rw [hcard, hAt0] at h3; omega)
        exact ⟨r', h1, h2, by rw [hcard, hAt0]; omega, (Reaches.one _).trans (by rw [hstep1]; exact hr2.trans hr')⟩

end BBLadder.Markov.Program
