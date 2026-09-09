import BBLadder.Markov.Conjecture

/-!
# Arithmetic behind the register program

`program.py` / `Program.lean` search for (x, y) with x² + y² + z² = 3xyz using
only additions and zero tests. The facts that make that search correct:

* `g_eq`: the y-loop's register g equals x² + y² + z² − 3xyz written as a natural
  number identity (with the loop's representation d + y² − 1 − b(y−1), b = 3xz).
* `hit_iff`: g = 0 at (x, y) iff (x, y, z) is a solution.
* `no_diag`: for z ≥ 3 no solution has x = y, so the ordered solution count is even
  and the machine's "third ordered hit" is the same as "second unordered pair".
* `f_strictMono`: for fixed x and z ≥ 2 the function y ↦ 3xzy − (x²+y²+z²) is
  strictly increasing on y ≤ z, so each x contributes at most one y ≤ z.

The statements are over ℤ where subtraction appears; the program keeps every
quantity non-negative by testing before subtracting, which is what `Program.lean`
tracks.
-/

namespace BBLadder.Markov.Arith

/-- The Markov form as a function into ℤ. -/
def F (x y z : ℤ) : ℤ := 3 * x * y * z - (x * x + y * y + z * z)

/-- The y-loop invariant: with d = x² + z² + 1 − 3xz and b = 3xz, the register
g after reaching y equals d + (y² − 1) − b(y − 1), and that is −F(x, y, z). -/
theorem g_eq (x y z : ℤ) :
    (x * x + z * z + 1 - 3 * x * z) + (y * y - 1) - 3 * x * z * (y - 1) = - F x y z := by
  unfold F; ring

/-- Consecutive differences of F in y: F(y+1) − F(y) = 3xz − (2y + 1). -/
theorem F_succ (x y z : ℤ) : F x (y + 1) z - F x y z = 3 * x * z - (2 * y + 1) := by
  unfold F; ring

/-- For z ≥ 2, 1 ≤ x and 1 ≤ y ≤ z the increment 3xz − (2y+1) is at least z − 1 > 0. -/
theorem F_increasing (x y z : ℤ) (hx : 1 ≤ x) (hz : 2 ≤ z) (hyz : y ≤ z) :
    F x y z < F x (y + 1) z := by
  have h := F_succ x y z
  nlinarith

/-- x-loop invariant: d(x) = x² − 3xz + z² + 1 and d(x+1) − d(x) = 2x + 1 − 3z. -/
theorem d_succ (x z : ℤ) :
    ((x + 1) * (x + 1) - 3 * (x + 1) * z + z * z + 1) - (x * x - 3 * x * z + z * z + 1)
      = 2 * x + 1 - 3 * z := by ring

/-- Across rounds: d0(z) = (z−1)(z−2) and d0(z+1) − d0(z) = 2(z+1) − 4. -/
theorem d0_succ (z : ℤ) : (z + 1 - 1) * (z + 1 - 2) - (z - 1) * (z - 2) = 2 * (z + 1) - 4 := by ring

/-- d(x) = x² − 3xz + z² + 1 is antitone in x on 1 ≤ x ≤ z: every x below a solution
keeps d ≥ 0, so the x-loop (which stops when d would go negative) reaches every x
that carries a solution. -/
theorem d_antitone (x x' z : ℤ) (hx' : 1 ≤ x') (hxx : x' ≤ x) (hxz : x ≤ z) :
    x * x - 3 * x * z + z * z + 1 ≤ x' * x' - 3 * x' * z + z * z + 1 := by
  nlinarith

/-- At a solution (x, y, z) with y ≥ 1 the x-loop's register d(x) = −F(x, 1, z) is
non-negative, because F is increasing in y up to y. -/
theorem d_nonneg_of_solution (x y z : ℤ) (hx : 1 ≤ x) (hz : 2 ≤ z) (hy : 1 ≤ y) (hyz : y ≤ z)
    (hsol : F x y z = 0) : 0 ≤ x * x - 3 * x * z + z * z + 1 := by
  have hdiff : F x y z - F x 1 z = (y - 1) * (3 * x * z - y - 1) := by unfold F; ring
  have hnn : 0 ≤ (y - 1) * (3 * x * z - y - 1) := mul_nonneg (by linarith) (by nlinarith)
  have hF1 : F x 1 z = 3 * x * z - (x * x + z * z + 1) := by unfold F; ring
  linarith

/-- A hit (F = 0) is exactly a solution of the Markov equation. -/
theorem hit_iff (x y z : ℕ) : F x y z = 0 ↔ x * x + y * y + z * z = 3 * x * y * z := by
  unfold F
  constructor
  · intro h; have := sub_eq_zero.mp h; exact_mod_cast this.symm
  · intro h; rw [sub_eq_zero]; exact_mod_cast h.symm

/-- For z ≥ 3 there is no Markov solution with x = y. -/
theorem no_diag (x z : ℕ) (hz : 3 ≤ z) : ¬ (x * x + x * x + z * z = 3 * x * x * z) := by
  intro h
  -- z² = x²(3z − 2), so x ∣ z; write z = x k, then k(3x − k) = 2, so k ∣ 2.
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at h; omega
    · exact hx
  have h1 : (z : ℤ) * z = (x : ℤ) * x * (3 * z - 2) := by
    have := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at this
    linear_combination this
  have hdvd : x ∣ z := by
    have : (x : ℤ) ^ 2 ∣ (z : ℤ) ^ 2 := ⟨3 * z - 2, by rw [pow_two, pow_two, h1]⟩
    have := (Int.pow_dvd_pow_iff two_ne_zero).mp this
    exact_mod_cast this
  obtain ⟨k, rfl⟩ := hdvd
  have hk : (k : ℤ) * (3 * x - k) = 2 := by
    have hxz : (x : ℤ) ≠ 0 := by exact_mod_cast hx.ne'
    have h2 : (x : ℤ) * x * (k * k) = (x : ℤ) * x * (3 * x * k - 2) := by
      push_cast at h1
      linear_combination h1
    have := mul_left_cancel₀ (mul_ne_zero hxz hxz) h2
    linear_combination -this
  have hk2 : (k : ℤ) ∣ 2 := ⟨3 * x - k, hk.symm⟩
  have hk2' : k ∣ 2 := by exact_mod_cast hk2
  have hkle : k ≤ 2 := Nat.le_of_dvd (by norm_num) hk2'
  interval_cases k
  · simp at hz
  · have hx1 : (x : ℤ) = 1 := by push_cast at hk; linarith
    have : x = 1 := by exact_mod_cast hx1
    subst this; simp at hz
  · have hx1 : (x : ℤ) = 1 := by push_cast at hk; linarith
    have : x = 1 := by exact_mod_cast hx1
    subst this; simp at hz

end BBLadder.Markov.Arith
