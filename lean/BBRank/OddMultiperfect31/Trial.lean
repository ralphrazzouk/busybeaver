import BBRank.OddMultiperfect31.Pointer
import BBRank.OddMultiperfect31.Subtract
import BBRank.OddMultiperfect31.Tape

/-! Residue-zero initialization, shifted divisibility, and capacity-marker framing for the actual 29-state kernel. -/

namespace BBRank.OddMultiperfect31
open Turing Multi
open M31 (machine)

@[simp] theorem ones_append (a b : ℕ) (L : List Bit) :
    ones a ++ (ones b ++ L) = ones (a + b) ++ L := by rw [← List.append_assoc, ← List.replicate_add]
@[simp] theorem zeros_append (a b : ℕ) (L : List Bit) :
    zeros a ++ (zeros b ++ L) = zeros (a + b) ++ L := by rw [← List.append_assoc, ← List.replicate_add]

theorem pointer_finish (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb r 0 L R)
      (lcfg 12 (ones lb ++ 0 :: (ones la ++ 0 :: L)) (0 :: (ones (r + 1) ++ 0 :: R))) := by
  unfold ptrCfg
  rstep31 8 0
  refine (scanR 8 1 (by row31) r _ _).trans machine ?_
  rstep31 9 1
  change Goes (lcfg 9 (0 :: 1 :: (ones r ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L)))) R) _
  lstep31 11 0
  refine (scanL 11 1 (by row31) (r + 1) _ _).trans machine ?_
  lstep31 12 0
  done31

theorem finish_nonzero (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) r 0 L R)
      (cfg 0 (ones (la + lb + 4) ++ 0 :: L) (ones r ++ 0 :: R)) := by
  refine (pointer_finish la (lb + 1) r L R).trans machine ?_
  change Goes (lcfg 12 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstep31 13 1
  refine (scanL 13 1 (by row31) lb _ _).trans machine ?_
  rstep31 14 1
  simp only [ones_cons]
  refine (scanR 14 1 (by row31) (lb + 1) _ _).trans machine ?_
  rstep31 26 1
  change Goes (cfg 26 (1 :: (ones (lb + 1) ++ 1 :: (ones la ++ 0 :: L))) (1 :: (ones r ++ 0 :: R))) _
  rstep31 0 1
  simp only [ones_cons]
  change Goes (cfg 0 (ones (lb + 4) ++ (ones la ++ 0 :: L)) (ones r ++ 0 :: R)) _
  rw [ones_append, show lb + 4 + la = la + lb + 4 by omega]
  done31

/-- The contracted g15/0 route leaves the first subtraction hole in place and enters SUB directly, even when the budget is empty. -/
theorem finish_zero (la r : ℕ) (X R : List Bit) :
    Goes (ptrCfg la 0 r 0 X R)
      (lcfg 16 (ones la ++ 0 :: X) (0 :: (0 :: (ones (r + 1) ++ 0 :: R)))) := by
  refine (pointer_finish la 0 r _ R).trans machine ?_
  lstep31 16 0
  done31

/-- g8 initialization starts the ring at zero, including when its length is one. -/
theorem start_trial (d r : ℕ) (L R : List Bit) :
    Goes (cfg 0 (ones (d + 1) ++ 0 :: L) (ones (r + 2) ++ 0 :: R))
      (ptrCfg 0 d 0 r L R) := by
  change Goes (cfg 0 (ones (d + 1) ++ 0 :: L) (1 :: 1 :: (ones r ++ 0 :: R))) _
  rstep31 1 1
  change Goes (lcfg 1 (1 :: 1 :: (ones (d + 1) ++ 0 :: L)) (ones r ++ 0 :: R)) _
  lstep31 2 0
  lstep31 5 1
  refine (sweepL 5 1 0 (by row31) (d + 1) _ _).trans machine ?_
  rstep31 6 0
  change Goes (cfg 6 (0 :: L) (0 :: (zeros d ++ 1 :: 0 :: (ones r ++ 0 :: R)))) _
  rstep31 7 0
  refine (sweepR 7 0 1 (by row31) d _ _).trans machine ?_
  done31

theorem trial_dvd_iff (d r : ℕ) : d + 1 ∣ d + r + 2 ↔ d + 1 ∣ r + 1 := by
  rw [show d + r + 2 = (d + 1) + (r + 1) by omega]
  exact (Nat.dvd_add_iff_right (dvd_refl (d + 1))).symm

/-- One source-preserving test of `d+1 | M-1`, followed by the known-one router; a divisor is subtracted from the framed budget with wrap-around. -/
theorem trial_step (C d r B : ℕ) (hC : 1 ≤ C) (hB : B ≤ C) :
    Goes (cfg 0 (ones (d + 1) ++ 0 :: budget C B) (ones (r + 2) ++ [0]))
      (cfg 0 (ones (d + 3) ++ 0 :: budget C (if d + 1 ∣ d + r + 2 then wsub C B (d + 1) else B))
        (ones r ++ [0])) := by
  refine (start_trial d r (budget C B) []).trans machine ?_
  obtain ⟨a, b, hlen, hmod, hr⟩ := pointer_run r 0 d 0 (budget C B) [] rfl
  simp only [Nat.zero_add] at hlen hmod hr
  refine hr.trans machine ?_
  by_cases hd : d + 1 ∣ d + r + 2
  · have hz := Nat.mod_eq_zero_of_dvd ((trial_dvd_iff d r).mp hd)
    have hb : b = 0 := by
      by_contra hb
      rw [hz, Nat.mod_eq_of_lt (by omega : a + 1 < d + 1)] at hmod
      omega
    subst b
    have ha : a = d := by omega
    subst a
    refine (finish_zero d r (budget C B) []).trans machine ?_
    have h := sub_hole_run d r C B [] [] hC hB
    simp only [List.append_nil] at h
    simpa only [if_pos hd, subHoleCfg, List.append_nil] using h
  · have hb : b ≠ 0 := by
      intro hb
      have ha : a = d := by omega
      rw [ha, Nat.mod_self] at hmod
      exact hd ((trial_dvd_iff d r).mpr (Nat.dvd_of_mod_eq_zero hmod))
    obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have h := finish_nonzero a b r (budget C B) []
    have he : a + b + 4 = d + 3 := by omega
    simpa only [if_neg hd, he] using h

end BBRank.OddMultiperfect31
