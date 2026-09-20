import BBRank.Oppermann28.Trial

/-! Unbounded primality and compositeness proofs for the actual modified gadget, including its two different exits. In the 28-state table the 29's `g1` is merged into `g9`, so the second cell of a candidate is read in `G9`; the merged-away row `g1/0` (the composite exit of the block `1`) and the boot row `g2/0` (the 29's prime exit of the block `2`) are never taken here, which is why `prime_run` needs `3 ≤ n` and `composite_run` needs `2 ≤ n`. -/

namespace BBRank.Oppermann28

open Turing Multi
open M28 (machine)

theorem trial_dvd_iff (d r : ℕ) : d + 2 ∣ d + r + 4 ↔ d + 2 ∣ r + 2 := by
  rw [show d + r + 4 = (d + 2) + (r + 2) by omega]
  exact (Nat.dvd_add_iff_right (dvd_refl (d + 2))).symm

theorem prime_from_last (a : ℕ) (L R : List Bit) :
    Goes (cfg G2 (ones a ++ 0 :: L) (1 :: 0 :: R)) (primeCfg (a + 1) L R) := by
  rstepOp G3 1
  change Goes (lcfg G3 (0 :: 1 :: (ones a ++ 0 :: L)) R) _
  lstepOp H8 1
  doneOp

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

/-- The first two cells initialize the first trial divisor, two, for candidates at least four. -/
theorem gadget_start (r : ℕ) (L R : List Bit) :
    Goes (cfg G0 (0 :: L) (ones (r + 4) ++ 0 :: R)) (ptrCfg 1 0 0 r L R) := by
  change Goes (cfg G0 (0 :: L) (1 :: 1 :: (ones (r + 2) ++ 0 :: R))) _
  rstepOp G9 1
  rstepOp G2 1
  exact start_trial 0 r L R

/-- The actual gadget's unbounded prime branch, with the modified separator-fill transition. The block `2` would take the boot row `g2/0`, so candidates start at three. -/
theorem prime_run (n : ℕ) (L R : List Bit) (hn : 3 ≤ n) (hp : Nat.Prime n) :
    Goes (cfg G0 (0 :: L) (ones n ++ 0 :: R)) (primeCfg n L R) := by
  rcases n with _ | _ | _ | _ | n
  · omega
  · omega
  · omega
  · rstepOp G9 1
    rstepOp G2 1
    exact prime_from_last 2 L R
  · have h := (gadget_start n L R).trans machine (trials_prime n 0 L R (by simpa using hp))
    simpa using h

/-- The actual gadget's unbounded composite branch restores the tape and fills the right separator before entering Y. The block `1` would take the merged-away row `g1/0`, so candidates start at two. -/
theorem composite_run (n : ℕ) (L R : List Bit) (hn : 2 ≤ n) (hp : ¬ Nat.Prime n) :
    Goes (cfg G0 (0 :: L) (ones n ++ 0 :: R)) (compCfg n L R) := by
  rcases n with _ | _ | _ | _ | n
  · omega
  · omega
  · exact False.elim (hp (by decide))
  · exact False.elim (hp (by decide))
  · obtain ⟨e, he, he2, heN⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp hp
    have h := (gadget_start n L R).trans machine
      (trials_composite n 0 L R ⟨e, by omega, by omega, by simpa using he⟩)
    simpa using h

end BBRank.Oppermann28
