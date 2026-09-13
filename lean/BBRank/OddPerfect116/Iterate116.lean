import BBRank.OddPerfect116.Nodes116

/-!
# Iterating a `while_decnz` loop at the register level

A simple loop of the compiled program is `while r ≠ 0: r -= 1; body`, where `body` increments
some other registers. At the register level one iteration is an `AReaches` from the loop head
pointer `P` back to `P` that changes the registers by a fixed function `f` and grows the gap.
Running it `n = R.r` times and then taking the exit gives the loop's total effect.

The gap is tracked through the invariant `|P| + z ≥ 51`; every iteration returns to `P` with a
gap at least as large as it started with, so the invariant is preserved and never needs to be
re-established.
-/

namespace BBRank.OddPerfect116.F116

open Multi Multi.Framework

/-- Reachability at a fixed pointer, gap abstracted by the invariant. -/
def RAt (P : List (Fin 2)) (R : R7) (P' : List (Fin 2)) (R' : R7) : Prop :=
  ∀ z, P.length + z ≥ 51 →
    ∃ z', P'.length + z' ≥ 51 ∧ AReaches ⟨P, z, R.toList, NREG⟩ ⟨P', z', R'.toList, NREG⟩

theorem RAt.refl (P : List (Fin 2)) (R : R7) : RAt P R P R :=
  fun z hz => ⟨z, hz, AReaches.refl _⟩

theorem RAt.trans {P R P' R' P'' R''} (h1 : RAt P R P' R') (h2 : RAt P' R' P'' R'') :
    RAt P R P'' R'' := by
  intro z hz
  obtain ⟨z', hz', h1'⟩ := h1 z hz
  obtain ⟨z'', hz'', h2'⟩ := h2 z' hz'
  exact ⟨z'', hz'', h1'.trans h2'⟩

/-- `RAt` with at least one abstract step. -/
def RAtPos (P : List (Fin 2)) (R : R7) (P' : List (Fin 2)) (R' : R7) : Prop :=
  ∀ z, P.length + z ≥ 51 →
    ∃ z', P'.length + z' ≥ 51 ∧ AReachesPos ⟨P, z, R.toList, NREG⟩ ⟨P', z', R'.toList, NREG⟩

theorem RAtPos.toRAt {P R P' R'} (h : RAtPos P R P' R') : RAt P R P' R' := by
  intro z hz
  obtain ⟨z', hz', h'⟩ := h z hz
  exact ⟨z', hz', h'.toAReaches⟩

theorem RAtPos.trans_right {P R P' R' P'' R''} (h1 : RAtPos P R P' R') (h2 : RAt P' R' P'' R'') :
    RAtPos P R P'' R'' := by
  intro z hz
  obtain ⟨z', hz', h1'⟩ := h1 z hz
  obtain ⟨z'', hz'', h2'⟩ := h2 z' hz'
  exact ⟨z'', hz'', h1'.trans_right h2'⟩

theorem RAtPos.trans_left {P R P' R' P'' R''} (h1 : RAt P R P' R') (h2 : RAtPos P' R' P'' R'') :
    RAtPos P R P'' R'' := by
  intro z hz
  obtain ⟨z', hz', h1'⟩ := h1 z hz
  obtain ⟨z'', hz'', h2'⟩ := h2 z' hz'
  exact ⟨z'', hz'', AReachesPos.trans_left h1' h2'⟩

/-- **Iteration.** A body that returns to its pointer and transforms the registers by `f`, valid
whenever `guard` holds and preserving `guard` for the next `n - 1` iterations, run `n` times. -/
theorem RAt.iterate (P : List (Fin 2)) (f : R7 → R7) (guard : R7 → Prop)
    (body : ∀ R, guard R → RAt P R P (f R)) :
    ∀ (n : ℕ) (R : R7), (∀ k, k < n → guard (f^[k] R)) → RAt P R P (f^[n] R) := by
  intro n
  induction n with
  | zero => intro R _; exact RAt.refl _ _
  | succ n ih =>
    intro R hg
    rw [Function.iterate_succ_apply]
    exact (body R (hg 0 (by omega))).trans (ih (f R) (fun k hk => by
      have := hg (k + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this))

/-- A `while r ≠ 0` loop whose body decrements `r`: run it `R.r` times, `r` reaches `0`. -/
theorem RAt.while_dec (P : List (Fin 2)) (f : R7 → R7) (r : R7 → ℕ)
    (hr : ∀ R, r (f R) = r R - 1)
    (body : ∀ R, 1 ≤ r R → RAt P R P (f R)) (R : R7) :
    RAt P R P (f^[r R] R) ∧ r (f^[r R] R) = 0 := by
  have hk : ∀ k R, r (f^[k] R) = r R - k := by
    intro k
    induction k with
    | zero => intro R; simp
    | succ k ih => intro R; rw [Function.iterate_succ_apply', hr, ih]; omega
  refine ⟨RAt.iterate P f (fun R => 1 ≤ r R) body (r R) R (fun k hk' => by
    show 1 ≤ r (f^[k] R)
    rw [hk]; omega), ?_⟩
  rw [hk]; omega

end BBRank.OddPerfect116.F116
