import BBRank.Legendre26.Pointer

/-! Completing one trial divisor on the actual table, including restoration of both pointer holes. In the 26 the state that receives the restored block is `H6` (index 22), which plays the 29's `g2` on a 1. -/

namespace BBRank.Legendre26

open Turing Multi
open M26 (machine)

@[simp] theorem ones_append (a b : ℕ) (L : List Bit) :
    ones a ++ (ones b ++ L) = ones (a + b) ++ L := by
  rw [← List.append_assoc, ← List.replicate_add]

/-- Composite exit after the `comp` scan has filled the right separator (`Y` = 17). -/
def compCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 26 2 := cfg 17 (ones (n + 1) ++ 0 :: L) R

/-- Prime exit: the g3 row has filled the right separator and entered `H8` (= 24). -/
def primeCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 26 2 := lcfg 24 (ones n ++ 0 :: L) (1 :: R)

theorem pointer_finish (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb r 0 L R)
      (lcfg 14 (ones lb ++ 0 :: (ones la ++ 0 :: L)) (0 :: (ones (r + 1) ++ 0 :: R))) := by
  unfold ptrCfg
  rstep26 10 0
  refine (scanR 10 1 (by row26) r _ _).trans machine ?_
  rstep26 11 1
  change Goes (lcfg 11 (0 :: 1 :: (ones r ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L)))) R) _
  lstep26 13 0
  refine (scanL 13 1 (by row26) (r + 1) _ _).trans machine ?_
  lstep26 14 0
  done26

/-- Residue zero restores the block and takes the genuine composite exit. -/
theorem finish_divides (la r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la 0 r 0 L R) (compCfg (la + r + 3) L R) := by
  refine (pointer_finish la 0 r L R).trans machine ?_
  rstep26 3 1
  change Goes (lcfg 3 (0 :: 1 :: (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  lstep26 16 1
  change Goes (cfg 16 (ones la ++ 0 :: L) (ones (r + 3) ++ 0 :: R)) _
  refine (scanR 16 1 (by row26) (r + 3) _ _).trans machine ?_
  rstep26 17 1
  unfold compCfg
  simp only [ones_append]
  have he : r + 3 + la = la + r + 3 := by omega
  rw [he]
  done26

/-- Nonzero residue restores both holes and returns to `H6` (the 29's g2) farther to the right. -/
theorem finish_nonzero (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) r 0 L R)
      (cfg 22 (ones (la + lb + 3) ++ 0 :: L) (ones (r + 1) ++ 0 :: R)) := by
  refine (pointer_finish la (lb + 1) r L R).trans machine ?_
  change Goes (lcfg 14 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstep26 0 1
  refine (scanL 0 1 (by row26) lb _ _).trans machine ?_
  rstep26 15 1
  simp only [ones_cons]
  refine (scanR 15 1 (by row26) (lb + 1) _ _).trans machine ?_
  rstep26 22 1
  simp only [ones_cons, List.tail_cons]
  change Goes (cfg 22 (ones (lb + 3) ++ (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  rw [ones_append, show lb + 3 + la = la + lb + 3 by omega]
  done26

/-- Initialize the two-pointer representation for the next divisor. -/
theorem start_trial (d r : ℕ) (L R : List Bit) :
    Goes (cfg 22 (ones (d + 2) ++ 0 :: L) (ones (r + 2) ++ 0 :: R))
      (ptrCfg 1 d 0 r L R) := by
  change Goes (cfg 22 (ones (d + 2) ++ 0 :: L) (1 :: 1 :: (ones r ++ 0 :: R))) _
  rstep26 2 1
  change Goes (lcfg 2 (1 :: 1 :: (ones (d + 2) ++ 0 :: L)) (ones r ++ 0 :: R)) _
  lstep26 3 0
  lstep26 4 1
  refine (sweepL 4 1 0 (by row26) (d + 2) _ _).trans machine ?_
  rstep26 6 0
  change Goes (cfg 6 (0 :: L) (0 :: 0 :: (zeros d ++ 1 :: 0 :: (ones r ++ 0 :: R)))) _
  rstep26 8 1
  rstep26 9 0
  refine (sweepR 9 0 1 (by row26) d _ _).trans machine ?_
  done26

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

end BBRank.Legendre26
