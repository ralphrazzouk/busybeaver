import BBLadder.Markov.Round
import BBLadder.Markov.Halts
import BBLadder.Markov.Program2

/-!
# A global invariant of `Program`, and the `Bounds` it yields

`Loops.lean` and `Round.lean` reason in big steps — a whole y-loop, a whole x-loop — and their
invariants `YInv`, `XInv` are stated at loop tops. `Program2`'s lockstep correspondence needs a
fact at *every* state the program passes through, so this file assembles those invariants into
one predicate `Inv` preserved by every `step`, and reads the `Bounds` off it.

The two branch-conditional bounds are where the closed forms earn their keep: the y-loop's
subtract branch needs `w + 2 ≤ b`, which fails only at `y = z` — and the loop can never be at
`y = z` because `g = −F(x, z, z) < 0` is impossible for a natural. Likewise the x-loop's continue
branch needs `v + 2 ≤ 3z`, impossible to violate because `d(z) = 1 − z² < 0`.
-/

namespace BBLadder.Markov.Program

open BBLadder.Markov.Arith

/-- Registers at `xNext`: the x-loop registers for `x`, with `g` free and `h ≤ 2`. -/
structure NInv (z x : ℕ) (r : Regs) : Prop where
  hz : 2 ≤ z
  hx : 1 ≤ x
  hxz : x ≤ z
  rz : r.z = z
  rv : r.v = 2 * x + 1
  rb : r.b = 3 * x * z
  rd : (r.d : ℤ) = x * x - 3 * x * z + z * z + 1
  rd0 : r.d0 = (z - 1) * (z - 2)
  rh : r.h ≤ 2

/-- The global invariant: at each location, the corresponding loop invariant. -/
def Inv (s : State) : Prop :=
  match s.loc with
  | .roundStart => ∃ z, RInv z s.r
  | .xTop => ∃ z x, XInv z x s.r
  | .yTop => ∃ z x y, YInv z x y s.r ∧ x ≤ z ∧ s.r.d0 = (z - 1) * (z - 2) ∧ s.r.h ≤ 2 ∧
      (s.r.d : ℤ) = x * x - 3 * x * z + z * z + 1 ∧ s.r.v = 2 * x + 1
  | .xNext => ∃ z x, NInv z x s.r
  | .halted => 2 ≤ s.r.z

theorem inv_start : Inv start := ⟨2, le_refl _, rfl, rfl⟩

/-- At the top of the y-loop, `y < z`: at `y = z` the register `g` would be negative. -/
theorem y_lt_z {z x y : ℕ} {r : Regs} (h : YInv z x y r) (hxz : x ≤ z) : y < z := by
  rcases Nat.lt_or_ge y z with hlt | hge
  · exact hlt
  · exfalso
    have hyz : y = z := by have := h.hyz; omega
    subst hyz
    have hpos := F_z_pos x y (by exact_mod_cast h.hx) (by exact_mod_cast hxz) (by exact_mod_cast h.hz)
    have hg : (0 : ℤ) ≤ r.g := by positivity
    rw [h.rg] at hg
    linarith

/-- At the top of the x-loop, `x < z`: at `x = z` the register `d` would be negative. -/
theorem x_lt_z_of_d {z x : ℕ} {d : ℕ} (hz : 2 ≤ z) (hxz : x ≤ z)
    (hd : (d : ℤ) = x * x - 3 * x * z + z * z + 1) : x < z := by
  rcases Nat.lt_or_ge x z with hlt | hge
  · exact hlt
  · exfalso
    have hxz' : x = z := by omega
    subst hxz'
    have hneg := d_z_neg (x : ℤ) (by exact_mod_cast hz)
    have h0 : (0 : ℤ) ≤ d := by positivity
    rw [hd] at h0
    linarith

/-- **`Inv` is preserved by `step`.** -/
theorem inv_step (s : State) (h : Inv s) : Inv (step s) := by
  obtain ⟨loc, r⟩ := s
  cases loc with
  | halted => exact h
  | roundStart =>
    obtain ⟨z, hz2, rz, rd0⟩ := h
    simp only at rz rd0
    rw [step_roundStart]
    refine ⟨z, 1, ⟨hz2, le_refl _, by omega, rz, rfl, by simp, ?_, rd0, by simp⟩⟩
    show ((r.d0 : ℕ) : ℤ) = (1 : ℤ) * 1 - 3 * 1 * z + z * z + 1
    rw [rd0]
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    push_cast; ring
  | xTop =>
    obtain ⟨z, x, hinv⟩ := h
    simp only at hinv
    have hxlt : x < z := x_lt_z_of_d hinv.hz hinv.hxz hinv.rd
    rw [step_xTop]
    refine ⟨z, x, 1, ⟨hinv.hz, hinv.hx, le_refl _, by omega, hinv.rz, ?_, rfl, ?_⟩,
      hinv.hxz, hinv.rd0, hinv.rh, hinv.rd, hinv.rv⟩
    · show r.b + 3 * r.z = 3 * x * z
      rw [hinv.rb, hinv.rz]
      have hx1 : 1 ≤ x := hinv.hx
      zify [hx1]; ring
    · show ((r.d : ℕ) : ℤ) = -F x 1 z
      rw [hinv.rd]; unfold F; ring
  | yTop =>
    obtain ⟨z, x, y, hy, hxz, rd0, rh, rd, rv⟩ := h
    simp only at hy rd0 rh rd rv
    have hylt : y < z := y_lt_z hy hxz
    rw [step_yTop]
    by_cases hg : r.g = 0
    · rw [if_pos hg]
      by_cases h3 : r.h + 1 = 3
      · rw [if_pos h3]; show 2 ≤ r.z; rw [hy.rz]; exact hy.hz
      · rw [if_neg h3]
        exact ⟨z, x, ⟨hy.hz, hy.hx, hxz, hy.rz, rv, hy.rb, rd, rd0, by show r.h + 1 ≤ 2; omega⟩⟩
    · rw [if_neg hg]
      by_cases hlt : r.g + r.w < r.b
      · rw [if_pos hlt]
        exact ⟨z, x, ⟨hy.hz, hy.hx, hxz, hy.rz, rv, hy.rb, rd, rd0, rh⟩⟩
      · rw [if_neg hlt]
        push_neg at hlt
        refine ⟨z, x, y + 1, ⟨hy.hz, hy.hx, by omega, hylt, hy.rz, hy.rb, ?_, ?_⟩, hxz, rd0, rh, rd, rv⟩
        · show r.w + 2 = 2 * (y + 1) + 1
          rw [hy.rw]; ring
        · show ((r.g + r.w - r.b : ℕ) : ℤ) = -F x (y + 1) z
          have hcast : ((r.g + r.w - r.b : ℕ) : ℤ) = (r.g : ℤ) + r.w - r.b := by
            rw [Nat.cast_sub hlt]; push_cast; ring
          rw [hcast, hy.rg, hy.rw, hy.rb]
          have hsucc : F x (y + 1) z = F x y z + (3 * x * z - (2 * y + 1)) := by
            have := F_succ x y z; linarith
          push_cast
          rw [hsucc]
          ring
  | xNext =>
    obtain ⟨z, x, hinv⟩ := h
    simp only at hinv
    have hxlt : x < z := x_lt_z_of_d hinv.hz hinv.hxz hinv.rd
    rw [step_xNext]
    by_cases hend : r.d + r.v < 3 * r.z
    · rw [if_pos hend]
      have hz2 := hinv.hz
      refine ⟨z + 1, by omega, by show r.z + 1 = z + 1; rw [hinv.rz], ?_⟩
      show r.d0 + 2 * (r.z + 1) - 4 = (z + 1 - 1) * (z + 1 - 2)
      rw [hinv.rd0, hinv.rz]
      obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
      simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        show k + 2 + 1 - 1 = k + 2 by omega, show k + 2 + 1 - 2 = k + 1 by omega]
      have : (k + 1) * k + 2 * (k + 2 + 1) = (k + 2) * (k + 1) + 4 := by ring
      omega
    · rw [if_neg hend]
      push_neg at hend
      refine ⟨z, x + 1, ⟨hinv.hz, by omega, hxlt, hinv.rz, ?_, ?_, ?_, hinv.rd0, hinv.rh⟩⟩
      · show r.v + 2 = 2 * (x + 1) + 1
        rw [hinv.rv]; ring
      · show r.b = 3 * (x + 1 - 1) * z
        rw [hinv.rb]; simp
      · show ((r.d + r.v - 3 * r.z : ℕ) : ℤ) = (x + 1) * (x + 1) - 3 * (x + 1) * z + z * z + 1
        have hcast : ((r.d + r.v - 3 * r.z : ℕ) : ℤ) = (r.d : ℤ) + r.v - 3 * r.z := by
          rw [Nat.cast_sub hend]; push_cast; ring
        rw [hcast, hinv.rd, hinv.rv, hinv.rz]
        push_cast; ring

theorem inv_run (i : ℕ) : Inv (run i) := by
  induction i with
  | zero => exact inv_start
  | succ i ih => simp only [run, Function.iterate_succ_apply']; exact inv_step _ ih

/-- **The bounds `Program2` needs hold everywhere.** -/
theorem bounds_of_inv (s : State) (h : Inv s) : Program2.Bounds s := by
  obtain ⟨loc, r⟩ := s
  cases loc with
  | halted =>
    simp [Program2.Bounds]
    exact h
  | roundStart =>
    obtain ⟨z, hz2, rz, -⟩ := h
    simp only at rz
    simp [Program2.Bounds]
    omega
  | xTop =>
    obtain ⟨z, x, hinv⟩ := h
    simp only at hinv
    have hxlt : x < z := x_lt_z_of_d hinv.hz hinv.hxz hinv.rd
    have hz2 := hinv.hz; have hx1 := hinv.hx
    simp [Program2.Bounds]
    rw [hinv.rz, hinv.rv]
    omega
  | yTop =>
    obtain ⟨z, x, y, hy, hxz, rd0, rh, rd, rv⟩ := h
    simp only at hy rd0 rh rd rv
    have hylt : y < z := y_lt_z hy hxz
    have hxlt : x < z := x_lt_z_of_d hy.hz hxz rd
    have hb : 3 * z ≤ r.b := by rw [hy.rb]; nlinarith [hy.hx]
    have hz2 := hy.hz; have hx1 := hy.hx; have hy1 := hy.hy
    simp [Program2.Bounds]
    rw [hy.rz, hy.rw, rv]
    omega
  | xNext =>
    obtain ⟨z, x, hinv⟩ := h
    simp only at hinv
    have hxlt : x < z := x_lt_z_of_d hinv.hz hinv.hxz hinv.rd
    have hb : 3 * z ≤ r.b := by rw [hinv.rb]; nlinarith [hinv.hx]
    have hz2 := hinv.hz; have hx1 := hinv.hx
    simp [Program2.Bounds]
    rw [hinv.rz, hinv.rv]
    omega

/-- **`Program2` runs in lockstep with `Program`, unconditionally.** -/
theorem corr_run_all (n : ℕ) : Program2.Corr (run n) (Program2.run n) :=
  Program2.corr_run n (fun i _ => bounds_of_inv _ (inv_run i))

/-- **`Program2` halts iff `Program` halts** — and so iff Markov's rule has a counterexample. -/
theorem program2_halts_iff : Program2.halts ↔ halts := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Program2.corr_loc _ _ (corr_run_all i)).mpr hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (Program2.corr_loc _ _ (corr_run_all i)).mp hi⟩

end BBLadder.Markov.Program
