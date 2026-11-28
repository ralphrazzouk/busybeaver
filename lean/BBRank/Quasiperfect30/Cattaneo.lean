import BBRank.Quasiperfect30.Halts
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Every quasiperfect number is odd (Cattaneo 1951)

If `σ(n) = 2n + 1` and `n = 2^a m` with `a ≥ 1` and `m` odd, then `σ(n) = (2^(a+1) - 1) σ(m)` is odd, so `σ(m)` is odd and the odd number `m` is a square `k²`. With `q = 2^(a+1) - 1` the equation gives `q (σ(m) - m) = m + 1`, so `q ∣ k² + 1`; but `q ≡ 3 (mod 4)` has a prime factor `p ≡ 3 (mod 4)`, and `-1` is not a square modulo such a prime. Hence the odd-only search of the 30-state machine covers every quasiperfect number, and the machine halts iff a quasiperfect number exists.
-/

namespace BBRank.Quasiperfect30
open ArithmeticFunction Finset

theorem sum_two_pow (n : ℕ) : ∑ i ∈ range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

/-- For an odd prime `p`, `σ(p^e)` is odd exactly when `e` is even. -/
theorem odd_sigma_prime_pow_iff {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Odd (σ 1 (p ^ e)) ↔ Even e := by
  rw [sigma_one_apply_prime_pow hp]
  have key : (∑ k ∈ range (e + 1), p ^ k) % 2 = (e + 1) % 2 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, Nat.odd_iff.mp hodd, one_pow]
      omega
  rw [Nat.odd_iff, key, Nat.even_iff]
  omega

/-- An odd number whose divisor sum is odd is a square. -/
theorem isSquare_of_odd_sigma {m : ℕ} (hm : Odd m) (hs : Odd (σ 1 m)) : IsSquare m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hm0] at hs
  have heven : ∀ p ∈ m.factorization.support, Even (m.factorization p) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpodd : Odd p := by
      rcases hpp.eq_two_or_odd' with h2 | h
      · subst h2
        have : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
        exact absurd (Nat.odd_iff.mp hm) (by omega)
      · exact h
    rw [← odd_sigma_prime_pow_iff hpp hpodd]
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have hdvd : σ 1 (p ^ m.factorization p) ∣ m.factorization.prod (fun p k => σ 1 (p ^ k)) :=
      Finset.dvd_prod_of_mem _ hp
    exact (Nat.not_even_iff_odd.mpr hs) (hev.two_dvd.trans hdvd |> even_iff_two_dvd.mpr)
  refine ⟨m.factorization.prod (fun p e => p ^ (e / 2)), ?_⟩
  rw [← Finsupp.prod_mul]
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm0]
  refine Finsupp.prod_congr (fun p hp => ?_)
  rw [← pow_add]
  congr 1
  obtain ⟨r, hr⟩ := heven p hp
  omega

/-- A number congruent to 3 modulo 4 has a prime factor congruent to 3 modulo 4. -/
theorem exists_prime_mod_four_eq_three (q : ℕ) (hq : q % 4 = 3) : ∃ p, p.Prime ∧ p ∣ q ∧ p % 4 = 3 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hq1 : q ≠ 1 := by omega
    have hp := Nat.minFac_prime hq1
    have hpq := Nat.minFac_dvd q
    set p := q.minFac with hpdef
    by_cases h3 : p % 4 = 3
    · exact ⟨p, hp, hpq, h3⟩
    · obtain ⟨r, hr⟩ := hpq
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | h
        · rw [h2] at hr; omega
        · exact h
      have h1 : p % 4 = 1 := by omega
      have hr4 : r % 4 = 3 := by
        have hm : q % 4 = (p % 4) * (r % 4) % 4 := by rw [hr]; exact Nat.mul_mod _ _ _
        rw [h1, hq, Nat.one_mul, Nat.mod_mod] at hm
        omega
      have hrq : r < q := by
        have h2 := hp.two_le
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h0 | h0
          · rw [h0, Nat.mul_zero] at hr; omega
          · exact h0
        rw [hr]; nlinarith
      obtain ⟨p', hpp, hpr, hp3⟩ := ih r hrq hr4
      exact ⟨p', hpp, hpr.trans ⟨p, by rw [hr, Nat.mul_comm]⟩, hp3⟩

/-- Cattaneo (1951): every quasiperfect number is odd. -/
theorem quasiperfect_odd {n : ℕ} (h : Quasiperfect n) : Odd n := by
  unfold Quasiperfect at h
  rw [← sigma_one_apply] at h
  have hn0 : n ≠ 0 := by rintro rfl; simp at h
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using hm
  exfalso
  have hcop : Nat.Coprime (2 ^ a) m := (Nat.coprime_two_left.mpr hm).pow_left a
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two] at h
  set S := σ 1 m with hS
  set Q := ∑ i ∈ range (a + 1), 2 ^ i with hQ
  have hQ1 : Q + 1 = 2 ^ (a + 1) := sum_two_pow (a + 1)
  have hSm : m ≤ S := by
    rw [hS, sigma_one_apply]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors_self m hm.pos.ne')
  -- `Q S = 2^(a+1) m + 1 = Q m + m + 1`
  have heq : Q * S = Q * m + m + 1 := by
    rw [h, show 2 * (2 ^ a * m) = 2 ^ (a + 1) * m by ring, ← hQ1]
    ring
  have hdvd : Q ∣ m + 1 := ⟨S - m, by rw [Nat.mul_sub, heq]; omega⟩
  have hSodd : Odd S := by
    have : Odd (Q * S) := by rw [h]; exact odd_two_mul_add_one _
    exact (Nat.odd_mul.mp this).2
  obtain ⟨k, hk⟩ := isSquare_of_odd_sigma hm hSodd
  have hQ4 : Q % 4 = 3 := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have : 2 ^ (b + 1 + 1) = 4 * 2 ^ b := by ring
    omega
  obtain ⟨p, hp, hpQ, hp3⟩ := exists_prime_mod_four_eq_three Q hQ4
  have hsq : IsSquare (-1 : ZMod Q) := by
    refine ⟨(k : ZMod Q), ?_⟩
    have h0 : ((m + 1 : ℕ) : ZMod Q) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [hk] at h0
    push_cast at h0
    linear_combination -h0
  exact hp.mod_four_ne_three_of_dvd_isSquare_neg_one hpQ hsq hp3

/-- The full statement: the actual 30-state table halts iff a quasiperfect number exists. -/
theorem halts_iff_exists_quasiperfect :
    Multi.Halts M30.machine (by decide : 0 < 30) ↔ ∃ n : ℕ, Quasiperfect n := by
  rw [halts_iff_exists_odd_quasiperfect]
  exact ⟨fun ⟨n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n, quasiperfect_odd h, h⟩⟩

end BBRank.Quasiperfect30
