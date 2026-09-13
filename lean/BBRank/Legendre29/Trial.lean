import BBRank.Legendre29.Pointer

/-! Completing one trial divisor on the actual table, including restoration of both pointer holes. -/

namespace BBRank.Legendre29

open Turing Multi
open M29 (machine)

@[simp] theorem ones_append (a b : ℕ) (L : List Bit) :
    ones a ++ (ones b ++ L) = ones (a + b) ++ L := by
  rw [← List.append_assoc, ← List.replicate_add]

/-- Composite exit after the `comp` scan has filled the right separator. -/
def compCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 29 2 := cfg 19 (ones (n + 1) ++ 0 :: L) R

/-- Prime exit: the modified g2/g3 row has filled the right separator and entered H8. -/
def primeCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 29 2 := lcfg 27 (ones n ++ 0 :: L) (1 :: R)

theorem pointer_finish (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb r 0 L R)
      (lcfg 15 (ones lb ++ 0 :: (ones la ++ 0 :: L)) (0 :: (ones (r + 1) ++ 0 :: R))) := by
  unfold ptrCfg
  rstep29 11 0
  refine (scanR 11 1 (by row29) r _ _).trans machine ?_
  rstep29 12 1
  change Goes (lcfg 12 (0 :: 1 :: (ones r ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L)))) R) _
  lstep29 14 0
  refine (scanL 14 1 (by row29) (r + 1) _ _).trans machine ?_
  lstep29 15 0
  done29

/-- Residue zero restores the block and takes the genuine composite exit, not Leng25's left-going state 16. -/
theorem finish_divides (la r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la 0 r 0 L R) (compCfg (la + r + 3) L R) := by
  refine (pointer_finish la 0 r L R).trans machine ?_
  rstep29 4 1
  change Goes (lcfg 4 (0 :: 1 :: (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  lstep29 18 1
  change Goes (cfg 18 (ones la ++ 0 :: L) (ones (r + 3) ++ 0 :: R)) _
  refine (scanR 18 1 (by row29) (r + 3) _ _).trans machine ?_
  rstep29 19 1
  unfold compCfg
  simp only [ones_append]
  have he : r + 3 + la = la + r + 3 := by omega
  rw [he]
  done29

/-- Nonzero residue restores both holes and returns to g2 farther to the right. -/
theorem finish_nonzero (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) r 0 L R)
      (cfg 2 (ones (la + lb + 3) ++ 0 :: L) (ones (r + 1) ++ 0 :: R)) := by
  refine (pointer_finish la (lb + 1) r L R).trans machine ?_
  change Goes (lcfg 15 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstep29 16 1
  refine (scanL 16 1 (by row29) lb _ _).trans machine ?_
  rstep29 17 1
  simp only [ones_cons]
  refine (scanR 17 1 (by row29) (lb + 1) _ _).trans machine ?_
  rstep29 2 1
  simp only [ones_cons, List.tail_cons]
  change Goes (cfg 2 (ones (lb + 3) ++ (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  rw [ones_append, show lb + 3 + la = la + lb + 3 by omega]
  done29

/-- Initialize the two-pointer representation for the next divisor. -/
theorem start_trial (d r : ℕ) (L R : List Bit) :
    Goes (cfg 2 (ones (d + 2) ++ 0 :: L) (ones (r + 2) ++ 0 :: R))
      (ptrCfg 1 d 0 r L R) := by
  change Goes (cfg 2 (ones (d + 2) ++ 0 :: L) (1 :: 1 :: (ones r ++ 0 :: R))) _
  rstep29 3 1
  change Goes (lcfg 3 (1 :: 1 :: (ones (d + 2) ++ 0 :: L)) (ones r ++ 0 :: R)) _
  lstep29 4 0
  lstep29 5 1
  refine (sweepL 5 1 0 (by row29) (d + 2) _ _).trans machine ?_
  rstep29 7 0
  change Goes (cfg 7 (0 :: L) (0 :: 0 :: (zeros d ++ 1 :: 0 :: (ones r ++ 0 :: R)))) _
  rstep29 9 1
  rstep29 10 0
  refine (sweepR 10 0 1 (by row29) d _ _).trans machine ?_
  done29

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

end BBRank.Legendre29
