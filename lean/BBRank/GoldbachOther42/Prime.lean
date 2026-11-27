import BBRank.GoldbachOther42.Trial

/-! Unbounded primality and compositeness proofs for the actual gadget with its search exits (`R1` and `C1`). Both are stated from `g1` after the block's first cell has been read, and from `g0`. -/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

theorem trial_dvd_iff (d r : ℕ) : d + 2 ∣ d + r + 4 ↔ d + 2 ∣ r + 2 := by
  rw [show d + r + 4 = (d + 2) + (r + 2) by omega]
  exact (Nat.dvd_add_iff_right (dvd_refl (d + 2))).symm

theorem prime_from_last (a : ℕ) (L R : List Bit) :
    Goes (cfg G2 (ones a ++ 0 :: L) (1 :: 0 :: R)) (primeCfg (a + 1) L R) := by
  rstepGo G3 1
  change Goes (lcfg G3 (0 :: 1 :: (ones a ++ 0 :: L)) R) _
  lstepGo R1 0
  change Goes (cfg R1 (ones a ++ 0 :: L) (1 :: 0 :: R)) _
  rstepGo R1 1
  rstepGo R2 1
  doneGo

/-- All remaining trial divisors are nondivisors for a prime input. -/
theorem trials_prime (r : ℕ) : ∀ d (L R : List Bit), Nat.Prime (d + r + 4) →
    Goes (ptrCfg 1 d 0 r L R) (primeCfg (d + r + 4) L R) := by
  induction r with
  | zero =>
    intro d L R hp
    cases d with
    | zero => exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
    | succ d =>
      have h := (finish_nonzero 1 d 0 L R).trans machine (prime_from_last (1 + d + 3) L R)
      simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1 d] using h
  | succ r ih =>
    intro d L R hp
    have hd : ¬ d + 2 ∣ r + 3 := by
      intro hd
      have hN : d + 2 ∣ d + (r + 1) + 4 := (trial_dvd_iff d (r + 1)).mpr hd
      have he := (hp.dvd_iff_eq (by omega : d + 2 ≠ 1)).mp hN
      omega
    have hp' : Nat.Prime (d + 1 + r + 4) := by
      convert hp using 1
      omega
    have h := (trial_nondivisor d r L R hd).trans machine (ih (d + 1) L R hp')
    simpa only [Nat.add_assoc, Nat.add_comm 1 r] using h

/-- A remaining proper divisor is eventually encountered; the finite search is justified by induction, not sampled runs. -/
theorem trials_composite (r : ℕ) : ∀ d (L R : List Bit),
    (∃ e, d + 2 ≤ e ∧ e < d + r + 4 ∧ e ∣ d + r + 4) →
    Goes (ptrCfg 1 d 0 r L R) (compCfg (d + r + 4) L R) := by
  induction r with
  | zero =>
    intro d L R ⟨e, he, heN, hd⟩
    by_cases ht : d + 2 ∣ 2
    · exact trial_divisor d 0 L R ht
    · have casesE : e = d + 2 ∨ e = d + 3 := by omega
      rcases casesE with rfl | rfl
      · exact False.elim (ht ((trial_dvd_iff d 0).mp hd))
      · have hx := Nat.dvd_sub (by omega : d + 3 ≤ d + 0 + 4) hd (dvd_refl (d + 3))
        simp at hx
  | succ r ih =>
    intro d L R ⟨e, he, heN, hd⟩
    by_cases ht : d + 2 ∣ r + 3
    · exact trial_divisor d (r + 1) L R ht
    · have hne : e ≠ d + 2 := by
        intro h
        subst e
        exact ht ((trial_dvd_iff d (r + 1)).mp hd)
      have hN : d + 1 + r + 4 = d + (r + 1) + 4 := by omega
      have hi := ih (d + 1) L R ⟨e, by omega, by omega, by rwa [hN]⟩
      have h := (trial_nondivisor d r L R ht).trans machine hi
      simpa only [hN] using h

/-- From `g1` on the second cell: initialize the first trial divisor, two, for candidates at least four. -/
theorem gadget_start_g1 (r : ℕ) (L R : List Bit) :
    Goes (cfg G1 (1 :: 0 :: L) (ones (r + 3) ++ 0 :: R)) (ptrCfg 1 0 0 r L R) := by
  change Goes (cfg G1 (1 :: 0 :: L) (1 :: (ones (r + 2) ++ 0 :: R))) _
  rstepGo G2 1
  exact start_trial 0 r L R

/-- The prime branch entered at `g1`, the block's first cell already read: the block has `n + 1` cells. -/
theorem prime_run_g1 (n : ℕ) (L R : List Bit) (hp : Nat.Prime (n + 1)) :
    Goes (cfg G1 (1 :: 0 :: L) (ones n ++ 0 :: R)) (primeCfg (n + 1) L R) := by
  have hn := hp.two_le
  rcases n with _ | _ | _ | n
  · omega
  · rstepGo G2 1
    change Goes (lcfg G2 (0 :: 1 :: 1 :: 0 :: L) R) _
    lstepGo R1 0
    change Goes (cfg R1 (1 :: 0 :: L) (1 :: 0 :: R)) _
    rstepGo R1 1
    rstepGo R2 1
    doneGo
  · rstepGo G2 1
    exact prime_from_last 2 L R
  · have h := (gadget_start_g1 n L R).trans machine (trials_prime n 0 L R (by simpa using hp))
    simpa using h

/-- The composite branch entered at `g1`. -/
theorem composite_run_g1 (n : ℕ) (L R : List Bit) (hp : ¬ Nat.Prime (n + 1)) :
    Goes (cfg G1 (1 :: 0 :: L) (ones n ++ 0 :: R)) (compCfg (n + 1) L R) := by
  rcases n with _ | _ | _ | n
  · change Goes (lcfg G1 (0 :: 1 :: 0 :: L) R) _
    lstepGo C1 0
    change Goes (cfg C1 (0 :: L) (1 :: 0 :: R)) _
    rstepGo C1 1
    rstepGo C2 0
    doneGo
  · exact False.elim (hp (by decide))
  · exact False.elim (hp (by decide))
  · obtain ⟨e, he, he2, heN⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp hp
    have h := (gadget_start_g1 n L R).trans machine
      (trials_composite n 0 L R ⟨e, by omega, by omega, by simpa using he⟩)
    simpa using h

/-- The actual gadget's unbounded prime branch from `g0` on the block's first cell. -/
theorem prime_run (n : ℕ) (L R : List Bit) (hp : Nat.Prime n) :
    Goes (cfg G0 (0 :: L) (ones n ++ 0 :: R)) (primeCfg n L R) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hp.two_le; omega⟩
  rstepGo G1 1
  exact prime_run_g1 n L R hp

/-- The actual gadget's unbounded composite branch from `g0` on the block's first cell. -/
theorem composite_run (n : ℕ) (L R : List Bit) (hn : 1 ≤ n) (hp : ¬ Nat.Prime n) :
    Goes (cfg G0 (0 :: L) (ones n ++ 0 :: R)) (compCfg n L R) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rstepGo G1 1
  exact composite_run_g1 n L R hp

end BBRank.GoldbachOther42
