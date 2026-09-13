import BBRank.WeakCollatz.Hand101
import BBRank.WeakCollatz.Program

/-!
# The halving loop of the 101-state weak Collatz machine: `v := T v`

From the head `N12` (`v.decnz`) with `t = 0`: each iteration takes two units of `v` and counts one
in `t`; when `v` is exhausted the count is moved back (`v := t`, even case), and when one unit is
left the count is moved back three times and two are added (`v := 3t + 2`, odd case). Both paths
end at `N21`, the start of the comparison.
-/

namespace BBRank.WeakCollatz.F101

open Multi Multi.Framework

abbrev pH : List (Fin 2) := [1, 1, 0, 1, 1, 1, 1]
abbrev pMove : List (Fin 2) := [1, 1, 0, 1, 1, 1, 1, 0, 1]

/-- One unit of the halving: `v −= 2; t += 1` (needs `v ≥ 2`), back to the head. -/
theorem halve_unit (R : R5) (hv : 2 ≤ R.v) :
    RAt pH R pH {R with v := R.v - 2, t := R.t + 1} := by
  have h1 : RAt pH R [1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1] {R with v := R.v - 1} :=
    fun z hz => ⟨_, by gap, (Nodes.N12_pos R z (by omega) (by gap)).toAReaches⟩
  have h2 : RAt _ {R with v := R.v - 1} [1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1] {R with v := R.v - 1 - 1} :=
    fun z hz => ⟨_, by gap, (Nodes.N15_pos {R with v := R.v - 1} z (by show 1 ≤ R.v - 1; omega) (by gap)).toAReaches⟩
  have h3 : RAt _ {R with v := R.v - 1 - 1} [1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1] {R with v := R.v - 1 - 1, t := R.t + 1} :=
    fun z hz => ⟨_, by gap, (Nodes.N18 _ z (by gap)).toAReaches⟩
  have h4 := node_rat (R := {R with v := R.v - 1 - 1, t := R.t + 1}) (P' := pH) (fun z hz => Nodes.N22 _ z (by gap)) (fun z hz => by gap)
  refine (((h1.trans h2).trans h3).trans h4).cast' ?_
  simp only [R5.mk.injEq, true_and, and_true]
  omega

def halveF (R : R5) : R5 := {R with v := R.v - 2, t := R.t + 1}

theorem halveF_iter (R : R5) : ∀ j, halveF^[j] R = {R with v := R.v - 2 * j, t := R.t + j} := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [halveF, R5.mk.injEq, true_and, and_true]
    omega

/-- **The step**: from the head with `t = 0`, `v := T v` at the start of the comparison. -/
theorem halve_run (R : R5) (ht : R.t = 0) : RAt pH R pMove {R with v := T R.v, t := 0} := by
  have hit := RAt.iterate pH halveF (fun R => 2 ≤ R.v)
    (fun R hg => halve_unit R hg) (R.v / 2) R (fun k hk => by
      rw [halveF_iter]; show 2 ≤ R.v - 2 * k; omega)
  rw [halveF_iter] at hit
  set q := R.v / 2 with hq
  rcases Nat.mod_two_eq_zero_or_one R.v with he | ho
  · -- even: v = 2q; the head's decnz fails; v := t
    have hv0 : R.v - 2 * q = 0 := by omega
    have hT : T R.v = q := by simp only [T, he]; simp
    have h1 : RAt pH {R with v := R.v - 2 * q, t := R.t + q} [1, 1, 0, 1, 1, 1, 1, 0, 0, 1] {R with v := R.v - 2 * q, t := R.t + q} :=
      fun z hz => ⟨_, by gap, (Nodes.N12_zero _ z hv0 (by gap)).toAReaches⟩
    have h2 := N16_loop {R with v := R.v - 2 * q, t := R.t + q}
    refine ((hit.trans h1).trans h2).cast' ?_
    simp only [R5.mk.injEq, true_and, and_true]
    omega
  · -- odd: v = 2q + 1; one unit left, the second decnz fails; v := 3t + 2
    have hv1 : R.v - 2 * q = 1 := by omega
    have hT : T R.v = 3 * q + 2 := by simp only [T, ho]; simp; omega
    set R1 : R5 := {R with v := R.v - 2 * q, t := R.t + q} with hR1
    have h1 : RAt pH R1 [1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1] {R1 with v := R1.v - 1} :=
      fun z hz => ⟨_, by gap, (Nodes.N12_pos _ z (by simp [hR1]; omega) (by gap)).toAReaches⟩
    have h2 : RAt _ {R1 with v := R1.v - 1} [1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1] {R1 with v := R1.v - 1} :=
      fun z hz => ⟨_, by gap, (Nodes.N15_zero _ z (by simp [hR1]; omega) (by gap)).toAReaches⟩
    have h3 := N19_loop {R1 with v := R1.v - 1}
    have h4 : RAt _ {R1 with v := R1.v - 1 + 3 * R1.t, t := 0} [1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1]
        {R1 with v := R1.v - 1 + 3 * R1.t + 1, t := 0} :=
      fun z hz => ⟨_, by gap, (Nodes.N24 _ z (by gap)).toAReaches⟩
    have h5 : RAt _ {R1 with v := R1.v - 1 + 3 * R1.t + 1, t := 0} [1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1]
        {R1 with v := R1.v - 1 + 3 * R1.t + 1 + 1, t := 0} :=
      fun z hz => ⟨_, by gap, (Nodes.N29 _ z (by gap)).toAReaches⟩
    have h6 := node_rat (R := {R1 with v := R1.v - 1 + 3 * R1.t + 1 + 1, t := 0}) (P' := pMove) (fun z hz => Nodes.N34 _ z (by gap)) (fun z hz => by gap)
    refine ((((((hit.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).cast' ?_
    simp only [hR1, R5.mk.injEq, true_and, and_true]
    omega

end BBRank.WeakCollatz.F101
