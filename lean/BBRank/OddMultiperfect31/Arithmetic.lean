import BBRank.OddMultiperfect31.Loop
import BBRank.OddPerfect.Program

/-! Odd-only arithmetic and the wrap-around budget. The visited odd divisors are exactly the proper divisors of an odd candidate; `n` units of wrap-around subtraction from a budget `B` leave a value congruent to `B - n` modulo the capacity and below it, so starting full at capacity `n`, the budget ends empty exactly when `n` divides the proper-divisor sum. -/

namespace BBRank.OddMultiperfect31
open Finset
open BBRank.OddPerfect (properSum)

/-- `n` divides the sum of its divisors: `n` is multiply perfect. -/
def Multiperfect (n : ℕ) : Prop := n ∣ ∑ i ∈ n.divisors, i

def term (n i : ℕ) : ℕ := if i ∣ n then i else 0

theorem cost_eq_sum (n k r : ℕ) :
    cost n k r = ∑ i ∈ range r, term n (2 * (k + i) + 1) := by
  induction r generalizing k with
  | zero => simp [cost]
  | succ r ih => simp [cost, term, sum_range_succ', ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem even_not_dvd_odd (n k : ℕ) (hn : Odd n) : ¬ 2 * k ∣ n := by
  rintro ⟨c, hc⟩
  have he : n = 2 * (k * c) := by rw [hc]; ring
  obtain ⟨j, hj⟩ := hn
  omega

/-- Pair the full range into even zero contributions and odd contributions. -/
theorem paired_sum (r n : ℕ) (hn : Odd n) :
    (∑ i ∈ range (2 * r + 1), term n i) = ∑ i ∈ range r, term n (2 * i + 1) := by
  induction r with
  | zero => simp [term]
  | succ r ih =>
    have he : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    have hz : term n (2 * r + 1 + 1) = 0 := by
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
      exact if_neg (even_not_dvd_odd n (r + 1) hn)
    rw [he, sum_range_succ (term n) (2 * r + 1 + 1), sum_range_succ (term n) (2 * r + 1),
      ih, sum_range_succ (fun i => term n (2 * i + 1)) r, hz, Nat.add_zero]

theorem cost_eq_properSum (r : ℕ) : cost (2 * r + 1) 0 r = properSum (2 * r + 1) := by
  unfold properSum
  rw [sum_filter]
  change cost (2 * r + 1) 0 r = ∑ i ∈ range (2 * r + 1), term (2 * r + 1) i
  rw [paired_sum r (2 * r + 1) ⟨r, rfl⟩, cost_eq_sum]
  simp only [Nat.zero_add]

theorem properSum_eq (n : ℕ) (hn : 0 < n) : properSum n = ∑ i ∈ n.properDivisors, i := by
  unfold properSum
  rw [Nat.filter_dvd_eq_properDivisors (Nat.ne_of_gt hn)]

theorem wstep_lt (C B : ℕ) (hC : 1 ≤ C) (hB : B ≤ C) : wstep C B < C := by
  unfold wstep; split_ifs <;> omega

theorem wsub_lt_of_lt (C : ℕ) (hC : 1 ≤ C) : ∀ n B, B < C → wsub C B n < C
  | 0, _, hB => hB
  | n + 1, B, hB => wsub_lt_of_lt C hC n _ (wstep_lt C B hC hB.le)

theorem wsub_lt (C : ℕ) (hC : 1 ≤ C) (n B : ℕ) (hB : B ≤ C) (hn : 1 ≤ n) : wsub C B n < C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact wsub_lt_of_lt C hC m _ (wstep_lt C B hC hB)

theorem wsub_mod (C : ℕ) (hC : 1 ≤ C) : ∀ n B, B ≤ C → (wsub C B n + n) % C = B % C
  | 0, B, _ => by simp [wsub]
  | n + 1, B, hB => by
    have ih := wsub_mod C hC n (wstep C B) (wstep_le C B hB)
    change (wsub C (wstep C B) n + (n + 1)) % C = B % C
    rw [← Nat.add_assoc, Nat.add_mod, ih, ← Nat.add_mod]
    unfold wstep
    split_ifs with h
    · subst h
      rw [Nat.sub_add_cancel hC, Nat.mod_self, Nat.zero_mod]
    · rw [Nat.sub_add_cancel (by omega)]

/-- Starting full, the budget ends empty exactly when the capacity divides the number of units. -/
theorem wsub_full_eq_zero_iff (C s : ℕ) (hC : 1 ≤ C) (hs : 1 ≤ s) : wsub C C s = 0 ↔ C ∣ s := by
  have hlt := wsub_lt C hC s C le_rfl hs
  have hmod := wsub_mod C hC s C le_rfl
  rw [Nat.mod_self] at hmod
  constructor
  · intro h0
    rw [h0, Nat.zero_add] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  · intro hd
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt] at hmod
    exact hmod

theorem multiperfect_iff_proper (n : ℕ) : Multiperfect n ↔ n ∣ ∑ i ∈ n.properDivisors, i := by
  unfold Multiperfect
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact (Nat.dvd_add_self_right).trans Iff.rfl

theorem properSum_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ ∑ i ∈ n.properDivisors, i := by
  have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le i) h1)

/-- The initial budget is the capacity `n`, one less than the physical span `n + 1`. -/
theorem criterion_iff_multiperfect (r : ℕ) (hr : 1 ≤ r) :
    wsub (2 * r + 1) (2 * r + 1) (cost (2 * r + 1) 0 r) = 0 ↔ Multiperfect (2 * r + 1) := by
  rw [cost_eq_properSum, properSum_eq _ (by omega), multiperfect_iff_proper]
  exact wsub_full_eq_zero_iff _ _ (by omega) (properSum_pos _ (by omega))

end BBRank.OddMultiperfect31
