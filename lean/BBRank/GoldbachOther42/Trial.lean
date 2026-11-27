import BBRank.GoldbachOther42.Pointer

/-! Completing one trial divisor on the actual table, including restoration of both pointer holes. The exits are the clean gadget's, routed into the search: a prime enters `R1` on the block's last cell, which fills the right separator and moves on in `R2`; a composite enters `C1` inside the block, which sweeps right and steps over the right separator into `C2`. Both exits therefore end at a configuration that does not depend on where inside the block the gadget stopped. -/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

/-- Composite exit: the block `1^n` and its right separator intact, the head on the next cell in `C2`. -/
def compCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 42 2 := cfg C2 (0 :: (ones n ++ 0 :: L)) R

/-- Prime exit: the block intact and its right separator filled, the head on the next cell in `R2`. -/
def primeCfg (n : ℕ) (L R : List Bit) : Multi.Cfg 42 2 := cfg R2 (1 :: (ones n ++ 0 :: L)) R

theorem pointer_finish (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb r 0 L R)
      (lcfg G15 (ones lb ++ 0 :: (ones la ++ 0 :: L)) (0 :: (ones (r + 1) ++ 0 :: R))) := by
  unfold ptrCfg
  rstepGo G11 0
  refine (scanR G11 1 (by rowGo) r _ _).trans machine ?_
  rstepGo G12 1
  change Goes (lcfg G12 (0 :: 1 :: (ones r ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L)))) R) _
  lstepGo G14 0
  refine (scanL G14 1 (by rowGo) (r + 1) _ _).trans machine ?_
  lstepGo G15 0
  doneGo

/-- Residue zero restores the block and takes the composite exit to the left. -/
theorem finish_divides (la r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la 0 r 0 L R) (compCfg (la + r + 3) L R) := by
  refine (pointer_finish la 0 r L R).trans machine ?_
  rstepGo G4 1
  change Goes (lcfg G4 (0 :: 1 :: (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  lstepGo C1 1
  change Goes (cfg C1 (ones la ++ 0 :: L) (1 :: 1 :: (ones (r + 1) ++ 0 :: R))) _
  rw [show (1 :: 1 :: (ones (r + 1) ++ 0 :: R) : List Bit) = ones (r + 3) ++ 0 :: R by
    simp [ones, List.replicate_succ]]
  refine (scanR C1 1 (by rowGo) (r + 3) _ _).trans machine ?_
  rstepGo C2 0
  unfold compCfg
  rw [ones_append, show r + 3 + la = la + r + 3 by omega]
  doneGo

/-- Nonzero residue restores both holes and returns to g2 farther to the right. -/
theorem finish_nonzero (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) r 0 L R)
      (cfg G2 (ones (la + lb + 3) ++ 0 :: L) (ones (r + 1) ++ 0 :: R)) := by
  refine (pointer_finish la (lb + 1) r L R).trans machine ?_
  change Goes (lcfg G15 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstepGo G18 1
  refine (scanL G18 1 (by rowGo) lb _ _).trans machine ?_
  rstepGo G19 1
  simp only [ones_cons]
  refine (scanR G19 1 (by rowGo) (lb + 1) _ _).trans machine ?_
  rstepGo G2 1
  simp only [ones_cons, List.tail_cons]
  change Goes (cfg G2 (ones (lb + 3) ++ (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  rw [ones_append, show lb + 3 + la = la + lb + 3 by omega]
  doneGo

/-- Initialize the two-pointer representation for the next divisor. -/
theorem start_trial (d r : ℕ) (L R : List Bit) :
    Goes (cfg G2 (ones (d + 2) ++ 0 :: L) (ones (r + 2) ++ 0 :: R))
      (ptrCfg 1 d 0 r L R) := by
  change Goes (cfg G2 (ones (d + 2) ++ 0 :: L) (1 :: 1 :: (ones r ++ 0 :: R))) _
  rstepGo G3 1
  change Goes (lcfg G3 (1 :: 1 :: (ones (d + 2) ++ 0 :: L)) (ones r ++ 0 :: R)) _
  lstepGo G4 0
  lstepGo G5 1
  refine (sweepL G5 1 0 (by rowGo) (d + 2) _ _).trans machine ?_
  rstepGo G7 0
  change Goes (cfg G7 (0 :: L) (0 :: 0 :: (zeros d ++ 1 :: 0 :: (ones r ++ 0 :: R)))) _
  rstepGo G9 1
  rstepGo G10 0
  refine (sweepR G10 0 1 (by rowGo) d _ _).trans machine ?_
  doneGo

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

end BBRank.GoldbachOther42
