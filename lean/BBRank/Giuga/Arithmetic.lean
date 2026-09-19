import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic for the actual Giuga congruence. The divisor criterion includes both the ordinary Giuga quotient condition and the Korselt condition. No machine table is imported. -/

namespace BBRank.Giuga

open Finset

def DivisorCriterion (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n →
    p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1)

def DivisorConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → DivisorCriterion n → Nat.Prime n

def PowerSum (n : ℕ) : ℕ := ∑ a in Finset.range n, a ^ (n - 1)

def GiugaConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → (PowerSum n + 1) % n = 0 → Nat.Prime n

theorem quotient_pos {n p : ℕ} (hn : 0 < n) (hp : Nat.Prime p) (hpn : p ∣ n) :
    1 ≤ n / p :=
  Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos

/-- The quotient form of Korselt's condition agrees with its usual exponent form. -/
theorem quotient_korselt_iff {n p : ℕ} (hn : 0 < n) (hp : Nat.Prime p) (hpn : p ∣ n) :
    (p - 1) ∣ (n / p - 1) ↔ (p - 1) ∣ (n - 1) := by
  have hq := quotient_pos hn hp hpn
  have hm := Nat.mul_div_cancel' hpn
  have he : n - 1 = (p - 1) * (n / p) + (n / p - 1) := by
    have hp' := hp.one_lt
    nlinarith [Nat.sub_add_cancel hq, Nat.sub_add_cancel (Nat.le_of_lt hp'),
      Nat.sub_add_cancel hn]
  rw [he]
  constructor
  · exact fun h => Nat.dvd_add (dvd_mul_right (p - 1) (n / p)) h
  · intro h
    simpa using Nat.dvd_sub' h (dvd_mul_right (p - 1) (n / p))

/-- This reformulation retains the ordinary Giuga clause, not just Korselt's condition. -/
theorem divisorCriterion_iff_quotient_and_korselt {n : ℕ} (hn : 0 < n) :
    DivisorCriterion n ↔
      ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ (n / p - 1) ∧ (p - 1) ∣ (n - 1) := by
  unfold DivisorCriterion
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpn =>
    and_congr Iff.rfl (quotient_korselt_iff hn hp hpn)

theorem quotient_not_dvd {n p : ℕ} (hn : 0 < n) (hp : Nat.Prime p) (hpn : p ∣ n)
    (hq : p ∣ (n / p - 1)) : ¬ p ∣ n / p := by
  intro h
  have hpos := quotient_pos hn hp hpn
  have hone : p ∣ 1 := by
    simpa only [Nat.sub_sub_self hpos] using Nat.dvd_sub' h hq
  exact hp.not_dvd_one hone

/-- Even the first quotient clause forces squarefreeness for positive inputs. -/
theorem squarefree_of_quotient_condition {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ (n / p - 1)) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  exact quotient_not_dvd hn hp hpn (h p hp hpn)
    ((Nat.dvd_div_iff_mul_dvd hpn).mpr hpp)

theorem divisorCriterion_squarefree {n : ℕ} (hn : 0 < n) (h : DivisorCriterion n) :
    Squarefree n :=
  squarefree_of_quotient_condition hn fun p hp hpn => (h p hp hpn).1

theorem prime_divisorCriterion {n : ℕ} (hn : Nat.Prime n) : DivisorCriterion n := by
  intro p hp hpn
  have : p = n := (Nat.dvd_prime hn).mp hpn |>.resolve_left hp.ne_one
  subst p
  simp [Nat.div_self hn.pos]

/-- Divisibility by a squarefree natural number can be checked at its prime divisors. -/
theorem squarefree_dvd_iff {n m : ℕ} (hn : Squarefree n) :
    n ∣ m ↔ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ m := by
  refine ⟨fun h p _ hpn => hpn.trans h, fun h => ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hn]
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.prime
  · intro p hp
    have hmem := Nat.mem_primeFactors.mp hp
    exact h p hmem.1 hmem.2.1

/-- The zero term can be added to the finite-field unit power sum when the exponent is positive. -/
theorem finiteField_sum_pow (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {k : ℕ} (hk : k ≠ 0) :
    (∑ x : K, x ^ k) = if Fintype.card K - 1 ∣ k then -1 else 0 := by
  let φ : Kˣ ↪ K := ⟨fun x => x, Units.ext⟩
  have hφ : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using isUnit_iff_ne_zero
  calc
    ∑ x : K, x ^ k = ∑ x ∈ univ \ {(0 : K)}, x ^ k := by
      rw [← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow hk, add_zero]
    _ = ∑ x : Kˣ, (x ^ k : K) := by simp [φ, ← hφ, univ.sum_map φ]
    _ = if Fintype.card K - 1 ∣ k then -1 else 0 := FiniteField.sum_pow_units K k

/-- A complete block of residues has the finite-field power sum. -/
theorem zmod_sum_range_prime {p k : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0) :
    (∑ a ∈ range p, (a : ZMod p) ^ k) = if p - 1 ∣ k then -1 else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr : (∑ a ∈ range p, (a : ZMod p) ^ k) = ∑ x : ZMod p, x ^ k := by
    refine Finset.sum_bij (s := range p) (t := (univ : Finset (ZMod p)))
      (fun (a : ℕ) _ => (a : ZMod p)) ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_univ _
    · intro a ha b hb hab
      have hv := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
        ZMod.val_natCast_of_lt (mem_range.mp hb)] using hv
    · intro x _
      exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro a ha
      rfl
  rw [hr, finiteField_sum_pow (ZMod p) hk, ZMod.card]

/-- Split the initial interval into complete residue blocks. -/
theorem zmod_sum_range_mul (p q k : ℕ) :
    (∑ a ∈ range (p * q), (a : ZMod p) ^ k) =
      (q : ZMod p) * ∑ a ∈ range p, (a : ZMod p) ^ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      Nat.cast_succ, add_mul, one_mul]

/-- Reduction modulo a prime divisor: either zero or minus the quotient. -/
theorem powerSum_cast_prime {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p) (hpn : p ∣ n) :
    (PowerSum n : ZMod p) = if p - 1 ∣ n - 1 then -((n / p : ℕ) : ZMod p) else 0 := by
  have hk : n - 1 ≠ 0 := by omega
  have hr : (∑ a ∈ range n, (a : ZMod p) ^ (n - 1)) =
      (n / p : ℕ) * ∑ a ∈ range p, (a : ZMod p) ^ (n - 1) := by
    calc
      _ = ∑ a ∈ range (p * (n / p)), (a : ZMod p) ^ (n - 1) := by
        rw [Nat.mul_div_cancel' hpn]
      _ = _ := zmod_sum_range_mul p (n / p) (n - 1)
  simp only [PowerSum, Nat.cast_sum, Nat.cast_pow]
  rw [hr, zmod_sum_range_prime hp hk]
  split_ifs <;> simp

/-- The congruence at a prime divisor imposes both quotient and exponent conditions. -/
theorem prime_dvd_powerSum_add_one_iff {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hpn : p ∣ n) :
    p ∣ PowerSum n + 1 ↔ p ∣ (n / p - 1) ∧ (p - 1) ∣ (n - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hq : p ∣ (n / p - 1) ↔ ((n / p : ℕ) : ZMod p) = 1 := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,
      Nat.cast_sub (quotient_pos (by omega) hp hpn), Nat.cast_one, sub_eq_zero]
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add, Nat.cast_one,
    powerSum_cast_prime hn hp hpn, hq]
  by_cases hk : p - 1 ∣ n - 1
  · simp only [hk, if_true, and_true, neg_add_eq_sub, sub_eq_zero]
    exact eq_comm
  · simp [hk]

/-- The actual Giuga congruence is equivalent to the two-clause divisor criterion. -/
theorem divisorCriterion_iff_dvd_powerSum_add_one {n : ℕ} (hn : 2 ≤ n) :
    DivisorCriterion n ↔ n ∣ PowerSum n + 1 := by
  have hnpos : 0 < n := by omega
  constructor
  · intro h
    apply (squarefree_dvd_iff (divisorCriterion_squarefree hnpos h)).mpr
    intro p hp hpn
    apply (prime_dvd_powerSum_add_one_iff hn hp hpn).mpr
    exact ⟨(h p hp hpn).1, (quotient_korselt_iff hnpos hp hpn).mp (h p hp hpn).2⟩
  · intro h
    apply (divisorCriterion_iff_quotient_and_korselt hnpos).mpr
    intro p hp hpn
    exact (prime_dvd_powerSum_add_one_iff hn hp hpn).mp (hpn.trans h)

theorem divisorCriterion_iff_powerSum_mod_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    DivisorCriterion n ↔ (PowerSum n + 1) % n = 0 := by
  rw [divisorCriterion_iff_dvd_powerSum_add_one hn, Nat.dvd_iff_mod_eq_zero]

theorem powerSum_squarefree {n : ℕ} (hn : 2 ≤ n) (h : n ∣ PowerSum n + 1) :
    Squarefree n :=
  divisorCriterion_squarefree (by omega) ((divisorCriterion_iff_dvd_powerSum_add_one hn).mpr h)

theorem prime_dvd_powerSum_add_one {n : ℕ} (hn : Nat.Prime n) : n ∣ PowerSum n + 1 :=
  (divisorCriterion_iff_dvd_powerSum_add_one hn.two_le).mp (prime_divisorCriterion hn)

theorem divisorConjecture_iff_giugaConjecture : DivisorConjecture ↔ GiugaConjecture := by
  constructor
  · intro h n hn hs
    exact h n hn ((divisorCriterion_iff_powerSum_mod_eq_zero hn).mpr hs)
  · intro h n hn hd
    exact h n hn ((divisorCriterion_iff_powerSum_mod_eq_zero hn).mp hd)

end BBRank.Giuga
