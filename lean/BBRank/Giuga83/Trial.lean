import BBRank.Giuga83.Pointer

/-! Completing one trial divisor on the actual table, including restoration of both pointer holes. -/

namespace BBRank.Giuga83

open Turing Multi
open M83 (machine)


/-- Composite exit after scanning the restored block, at its unchanged right separator. -/
def compCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 83 2 := cfg 26 (ones n ++ 0 :: L) (0 :: R)

/-- Prime exit on the last block cell, with both separators unchanged. -/
def primeCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 83 2 := lcfg 49 (ones n ++ 0 :: L) (0 :: R)

theorem pointer_finish (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb r 0 L R)
      (lcfg 46 (ones lb ++ 0 :: (ones la ++ 0 :: L)) (0 :: (ones (r + 1) ++ 0 :: R))) := by
  unfold ptrCfg
  rstep83 42 0
  refine (scanR 42 1 (by row83) r _ _).trans machine ?_
  rstep83 43 1
  change Goes (lcfg 43 (0 :: 1 :: (ones r ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L)))) R) _
  lstep83 45 0
  refine (scanL 45 1 (by row83) (r + 1) _ _).trans machine ?_
  lstep83 46 0
  done83

/-- Residue zero restores the block and takes the genuine composite exit, not Leng25's left-going state 16. -/
theorem finish_divides (la r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la 0 r 0 L R) (compCfg (la + r + 3) L R) := by
  refine (pointer_finish la 0 r L R).trans machine ?_
  rstep83 35 1
  change Goes (lcfg 35 (0 :: 1 :: (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  lstep83 26 1
  change Goes (cfg 26 (ones la ++ 0 :: L) (ones (r + 3) ++ 0 :: R)) _
  refine (scanR 26 1 (by row83) (r + 3) _ _).trans machine ?_
  unfold compCfg
  simp only [ones_append]
  have he : r + 3 + la = la + r + 3 := by omega
  rw [he]
  done83

/-- Nonzero residue restores both holes and returns to g2 farther to the right. -/
theorem finish_nonzero (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) r 0 L R)
      (cfg 33 (ones (la + lb + 3) ++ 0 :: L) (ones (r + 1) ++ 0 :: R)) := by
  refine (pointer_finish la (lb + 1) r L R).trans machine ?_
  change Goes (lcfg 46 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstep83 47 1
  refine (scanL 47 1 (by row83) lb _ _).trans machine ?_
  rstep83 48 1
  simp only [ones_cons]
  refine (scanR 48 1 (by row83) (lb + 1) _ _).trans machine ?_
  rstep83 33 1
  simp only [ones_cons, List.tail_cons]
  change Goes (cfg 33 (ones (lb + 3) ++ (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  rw [ones_append, show lb + 3 + la = la + lb + 3 by omega]
  done83

/-- Initialize the two-pointer representation for the next divisor. -/
theorem start_trial (d r : ℕ) (L R : List Bit) :
    Goes (cfg 33 (ones (d + 2) ++ 0 :: L) (ones (r + 2) ++ 0 :: R))
      (ptrCfg 1 d 0 r L R) := by
  change Goes (cfg 33 (ones (d + 2) ++ 0 :: L) (1 :: 1 :: (ones r ++ 0 :: R))) _
  rstep83 34 1
  change Goes (lcfg 34 (1 :: 1 :: (ones (d + 2) ++ 0 :: L)) (ones r ++ 0 :: R)) _
  lstep83 35 0
  lstep83 36 1
  refine (sweepL 36 1 0 (by row83) (d + 2) _ _).trans machine ?_
  rstep83 38 0
  change Goes (cfg 38 (0 :: L) (0 :: 0 :: (zeros d ++ 1 :: 0 :: (ones r ++ 0 :: R)))) _
  rstep83 40 1
  rstep83 41 0
  refine (sweepR 41 0 1 (by row83) d _ _).trans machine ?_
  done83

/-- If `d + 2` does not divide the remaining count, increase the trial divisor by one. -/
theorem trial_nondivisor (d r : ℕ) (L R : List Bit) (hd : ¬ d + 2 ∣ r + 3) :
    Goes (ptrCfg 1 d 0 (r + 1) L R) (ptrCfg 1 (d + 1) 0 r L R) := by
  obtain ⟨a, b, hlen, hmod, hr⟩ := pointer_run (r + 1) 1 d 0 L R (by omega) rfl
  simp only [Nat.zero_add] at hmod hr
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = d + 1 := by omega
    rw [ha] at hmod
    have he : 1 + d + 1 = d + 2 := by omega
    rw [he, Nat.mod_self] at hmod
    exact hd (Nat.dvd_of_mod_eq_zero hmod)
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  refine hr.trans machine ((finish_nonzero a b (r + 1) L R).trans machine ?_)
  have he : a + b + 3 = (d + 1) + 2 := by omega
  rw [he]
  exact start_trial (d + 1) r L R

/-- An exact divisor leads to the composite exit on the restored full candidate. -/
theorem trial_divisor (d r : ℕ) (L R : List Bit) (hd : d + 2 ∣ r + 2) :
    Goes (ptrCfg 1 d 0 r L R) (compCfg (d + r + 4) L R) := by
  obtain ⟨a, b, hlen, hmod, hr⟩ := pointer_run r 1 d 0 L R (by omega) rfl
  simp only [Nat.zero_add] at hmod hr
  have he : 1 + d + 1 = d + 2 := by omega
  rw [he] at hmod
  have hz : (r + 2) % (d + 2) = 0 := Nat.mod_eq_zero_of_dvd hd
  have hb : b = 0 := by
    by_contra hb
    have ha : a + 1 < d + 2 := by omega
    rw [hz, Nat.mod_eq_of_lt ha] at hmod
    omega
  subst b
  have ha : a = d + 1 := by omega
  subst a
  have hf := finish_divides (d + 1) r L R
  have h := hr.trans machine hf
  simpa only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 r] using h

end BBRank.Giuga83
