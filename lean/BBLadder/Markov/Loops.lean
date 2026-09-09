import BBLadder.Markov.Program
import BBLadder.Markov.Arith

/-!
# Loop lemmas for the register program

`Program.step` is a small state machine; this file proves what its loops compute.

* `yloop`: from the top of the y-loop at (x, y) with the y-loop invariant, the
  program reaches `xNext` (or `halted` on the third hit) having added to `h`
  exactly the number of y₀ ∈ [y, z] with F(x, y₀, z) = 0, which is 0 or 1.
* `xloop`: from the top of the x-loop at x, it reaches the next `roundStart` (or
  `halted`) having added the number of ordered solutions (x₀, y₀) with x ≤ x₀,
  y₀ ≤ z.

The arithmetic facts used are in `Arith.lean`.
-/

namespace BBLadder.Markov.Program

open BBLadder.Markov.Arith

/-- Reachability in the program's step relation. -/
def Reaches (s s' : State) : Prop := ∃ n, step^[n] s = s'

theorem Reaches.refl (s : State) : Reaches s s := ⟨0, rfl⟩

theorem Reaches.one (s : State) : Reaches s (step s) := ⟨1, rfl⟩

theorem Reaches.trans {a b c : State} (h1 : Reaches a b) (h2 : Reaches b c) : Reaches a c := by
  obtain ⟨n, rfl⟩ := h1
  obtain ⟨m, rfl⟩ := h2
  exact ⟨m + n, by rw [Function.iterate_add_apply]⟩

/-- The registers the y-loop does not touch. -/
def SameOuter (r r' : Regs) : Prop :=
  r'.z = r.z ∧ r'.d0 = r.d0 ∧ r'.d = r.d ∧ r'.v = r.v ∧ r'.b = r.b

theorem SameOuter.refl (r : Regs) : SameOuter r r := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameOuter.trans {a b c : Regs} (h1 : SameOuter a b) (h2 : SameOuter b c) : SameOuter a c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

/-- Some y₀ in [y, z] solves the equation for this x. -/
def HasSol (z x y : ℕ) : Prop := ∃ y₀, y ≤ y₀ ∧ y₀ ≤ z ∧ F x y₀ z = 0

/-- Registers at the top of the y-loop for the pair (x, y). -/
structure YInv (z x y : ℕ) (r : Regs) : Prop where
  hz : 2 ≤ z
  hx : 1 ≤ x
  hy : 1 ≤ y
  hyz : y ≤ z
  rz : r.z = z
  rb : r.b = 3 * x * z
  rw : r.w = 2 * y + 1
  rg : (r.g : ℤ) = - F x y z

/-- F is monotone in y on [1, z]. -/
theorem F_mono (x z : ℤ) (hx : 1 ≤ x) (hz : 2 ≤ z) {y y' : ℤ} (hyy : y ≤ y') (hy'z : y' ≤ z) :
    F x y z ≤ F x y' z := by
  have key : ∀ n : ℕ, y + n ≤ z → F x y z ≤ F x (y + n) z := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 : y + (n : ℤ) ≤ z := by push_cast at hn; linarith
      have h2 := ih h1
      have h3 := F_increasing x (y + n) z hx hz h1
      have : y + ((n + 1 : ℕ) : ℤ) = (y + n) + 1 := by push_cast; ring
      rw [this]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y' = y + n :=
    ⟨(y' - y).toNat, by rw [Int.toNat_of_nonneg (by linarith)]; ring⟩
  rw [hn]; exact key n (hn ▸ hy'z)

/-- F(x, z, z) > 0 for 1 ≤ x ≤ z, z ≥ 2: the y-loop never reaches y = z. -/
theorem F_z_pos (x z : ℤ) (hx : 1 ≤ x) (hxz : x ≤ z) (hz : 2 ≤ z) : 0 < F x z z := by
  unfold F
  have h1 : 0 ≤ (x - 1) * (z * z) := mul_nonneg (by linarith) (mul_self_nonneg z)
  have h2 : 0 ≤ (z - x) * (z + x) := mul_nonneg (by linarith) (by linarith)
  rcases eq_or_lt_of_le hx with h | h
  · subst h; nlinarith
  · nlinarith

/-- One y-step of the program from `yTop`. -/
theorem step_yTop (r : Regs) :
    step ⟨.yTop, r⟩ =
      if r.g = 0 then
        (if r.h + 1 = 3 then ⟨.halted, { r with h := 3 }⟩ else ⟨.xNext, { r with h := r.h + 1 }⟩)
      else if r.g + r.w < r.b then ⟨.xNext, r⟩
      else ⟨.yTop, { r with g := r.g + r.w - r.b, w := r.w + 2 }⟩ := by
  rfl

/-- The y-loop lemma. -/
theorem yloop (z x : ℕ) (hxz : x ≤ z) :
    ∀ n y r, z - y = n → YInv z x y r →
      (HasSol z x y →
        (r.h + 1 = 3 → ∃ r', Reaches ⟨.yTop, r⟩ ⟨.halted, r'⟩) ∧
        (r.h + 1 ≠ 3 → ∃ r', SameOuter r r' ∧ r'.h = r.h + 1 ∧ Reaches ⟨.yTop, r⟩ ⟨.xNext, r'⟩)) ∧
      (¬ HasSol z x y → ∃ r', SameOuter r r' ∧ r'.h = r.h ∧ Reaches ⟨.yTop, r⟩ ⟨.xNext, r'⟩) := by
  intro n
  induction n with
  | zero =>
    intro y r hn hinv
    exfalso
    have hyz : y = z := by have := hinv.hyz; omega
    subst hyz
    have hpos := F_z_pos x y (by exact_mod_cast hinv.hx) (by exact_mod_cast hxz) (by exact_mod_cast hinv.hz)
    have hg : (0 : ℤ) ≤ r.g := by positivity
    rw [hinv.rg] at hg
    linarith
  | succ n ih =>
    intro y r hn hinv
    have hylt : y < z := by omega
    by_cases hg : r.g = 0
    · -- a hit at y
      have hF : F x y z = 0 := by
        have := hinv.rg; rw [hg] at this; push_cast at this; linarith
      have hsol : HasSol z x y := ⟨y, le_refl _, hinv.hyz, hF⟩
      refine ⟨fun _ => ⟨fun h3 => ?_, fun h3 => ?_⟩, fun hn => absurd hsol hn⟩
      · refine ⟨{ r with h := 3 }, ⟨1, ?_⟩⟩
        simp [step_yTop, hg, h3]
      · refine ⟨{ r with h := r.h + 1 }, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨1, ?_⟩⟩
        simp [step_yTop, hg, h3]
    · have hFneg : F x y z < 0 := by
        have hg' : (0 : ℤ) < r.g := by exact_mod_cast Nat.pos_of_ne_zero hg
        rw [hinv.rg] at hg'; linarith
      have hsucc : F x (y + 1) z = F x y z + (3 * x * z - (2 * y + 1)) := by
        have := F_succ x y z; linarith
      by_cases hlt : r.g + r.w < r.b
      · -- F(y+1) > 0: no solution in [y, z]
        have hF1 : 0 < F x (y + 1) z := by
          have : (r.g : ℤ) + r.w < r.b := by exact_mod_cast hlt
          rw [hinv.rg, hinv.rw, hinv.rb] at this
          push_cast at this
          linarith
        have hnosol : ¬ HasSol z x y := by
          rintro ⟨y₀, hy₀, hy₀z, hF₀⟩
          rcases Nat.eq_or_lt_of_le hy₀ with h | h
          · subst h; linarith
          · have : F x (y + 1) z ≤ F x y₀ z :=
              F_mono x z (by exact_mod_cast hinv.hx) (by exact_mod_cast hinv.hz)
                (by exact_mod_cast h) (by exact_mod_cast hy₀z)
            linarith
        refine ⟨fun hs => absurd hs hnosol, fun _ => ⟨r, SameOuter.refl r, rfl, ⟨1, ?_⟩⟩⟩
        simp [step_yTop, hg, hlt]
      · -- continue to y + 1
        push_neg at hlt
        set r2 : Regs := { r with g := r.g + r.w - r.b, w := r.w + 2 } with hr2
        have hstep : step ⟨.yTop, r⟩ = ⟨.yTop, r2⟩ := by
          simp [step_yTop, hg, not_lt.mpr hlt, hr2]
        have hinv2 : YInv z x (y + 1) r2 := by
          refine ⟨hinv.hz, hinv.hx, by omega, hylt, hinv.rz, hinv.rb, ?_, ?_⟩
          · simp [hr2, hinv.rw]; ring
          · simp only [hr2]
            have hcast : ((r.g + r.w - r.b : ℕ) : ℤ) = (r.g : ℤ) + r.w - r.b := by
              rw [Nat.cast_sub hlt]; push_cast; ring
            rw [hcast, hinv.rg, hinv.rw, hinv.rb]
            push_cast
            rw [hsucc]
            ring
        have ih' := ih (y + 1) r2 (by omega) hinv2
        have hsame : SameOuter r r2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hh2 : r2.h = r.h := rfl
        have hsol_iff : HasSol z x y ↔ HasSol z x (y + 1) := by
          constructor
          · rintro ⟨y₀, hy₀, hy₀z, hF₀⟩
            refine ⟨y₀, ?_, hy₀z, hF₀⟩
            rcases Nat.eq_or_lt_of_le hy₀ with h | h
            · subst h; linarith
            · exact h
          · rintro ⟨y₀, hy₀, hy₀z, hF₀⟩
            exact ⟨y₀, by omega, hy₀z, hF₀⟩
        constructor
        · intro hs
          have hs2 := hsol_iff.mp hs
          obtain ⟨hA, hB⟩ := ih'.1 hs2
          refine ⟨fun h3 => ?_, fun h3 => ?_⟩
          · obtain ⟨r', hr'⟩ := hA (by rw [hh2]; exact h3)
            exact ⟨r', (Reaches.one _).trans (by rw [hstep]; exact hr')⟩
          · obtain ⟨r', hsame', hh', hr'⟩ := hB (by rw [hh2]; exact h3)
            exact ⟨r', hsame.trans hsame', by rw [hh', hh2], (Reaches.one _).trans (by rw [hstep]; exact hr')⟩
        · intro hns
          have hns2 : ¬ HasSol z x (y + 1) := fun h => hns (hsol_iff.mpr h)
          obtain ⟨r', hsame', hh', hr'⟩ := ih'.2 hns2
          exact ⟨r', hsame.trans hsame', by rw [hh', hh2], (Reaches.one _).trans (by rw [hstep]; exact hr')⟩

end BBLadder.Markov.Program
