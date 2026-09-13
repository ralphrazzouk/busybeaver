import BBRank.OddPerfect34.Pointer
import BBRank.OddPerfect34.Subtract
import BBRank.OddPerfect34.Tape

/-! Actual fixed-span divisor tests, with separate proofs of both the restored nondivisor path and the subtraction call. -/

namespace BBRank.OddPerfect34
open Turing Multi
open M34 (machine)

@[simp] theorem ones_append (a b : ℕ) (L : List Bit) :
    ones a ++ (ones b ++ L) = ones (a + b) ++ L := by
  rw [← List.append_assoc, ← List.replicate_add]

theorem pointer_finish (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb r 0 L R)
      (lcfg 14 (ones lb ++ 0 :: (ones la ++ 0 :: L)) (0 :: (ones (r + 1) ++ 0 :: R))) := by
  unfold ptrCfg
  rstep34 0 0
  refine (scanR 0 1 (by row34) r _ _).trans machine ?_
  rstep34 11 1
  change Goes (lcfg 11 (0 :: 1 :: (ones r ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L)))) R) _
  lstep34 13 0
  refine (scanL 13 1 (by row34) (r + 1) _ _).trans machine ?_
  lstep34 14 0
  done34

theorem finish_nonzero (la lb r : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) r 0 L R)
      (cfg 2 (ones (la + lb + 3) ++ 0 :: L) (ones (r + 1) ++ 0 :: R)) := by
  refine (pointer_finish la (lb + 1) r L R).trans machine ?_
  change Goes (lcfg 14 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstep34 15 1
  refine (scanL 15 1 (by row34) lb _ _).trans machine ?_
  rstep34 16 1
  simp only [ones_cons]
  refine (scanR 16 1 (by row34) (lb + 1) _ _).trans machine ?_
  rstep34 2 1
  simp only [ones_cons, List.tail_cons]
  change Goes (cfg 2 (ones (lb + 3) ++ (ones la ++ 0 :: L)) (ones (r + 1) ++ 0 :: R)) _
  rw [ones_append, show lb + 3 + la = la + lb + 3 by omega]
  done34

theorem finish_zero (la r s : ℕ) (L R : List Bit) :
    Goes (ptrCfg la 0 r 0 (ones s ++ 0 :: L) R)
      (subCfg (la + 1) s L (0 :: (ones (r + 1) ++ 0 :: R))) := by
  refine (pointer_finish la 0 r _ R).trans machine ?_
  rstep34 4 1
  change Goes (lcfg 4 (0 :: 1 :: (ones la ++ 0 :: (ones s ++ 0 :: L))) (ones (r + 1) ++ 0 :: R)) _
  lstep34 17 0
  done34

theorem start_trial (d r : ℕ) (L R : List Bit) :
    Goes (cfg 2 (ones (d + 2) ++ 0 :: L) (ones (r + 2) ++ 0 :: R))
      (ptrCfg 1 d 0 r L R) := by
  change Goes (cfg 2 (ones (d + 2) ++ 0 :: L) (1 :: 1 :: (ones r ++ 0 :: R))) _
  rstep34 3 1
  change Goes (lcfg 3 (1 :: 1 :: (ones (d + 2) ++ 0 :: L)) (ones r ++ 0 :: R)) _
  lstep34 4 0
  lstep34 5 1
  refine (sweepL 5 1 0 (by row34) (d + 2) _ _).trans machine ?_
  rstep34 7 0
  change Goes (cfg 7 (0 :: L) (0 :: 0 :: (zeros d ++ 1 :: 0 :: (ones r ++ 0 :: R)))) _
  rstep34 9 1
  rstep34 10 0
  refine (sweepR 10 0 1 (by row34) d _ _).trans machine ?_
  done34

theorem trial_dvd_iff (d r : ℕ) : d + 2 ∣ d + r + 4 ↔ d + 2 ∣ r + 2 := by
  rw [show d + r + 4 = (d + 2) + (r + 2) by omega]
  exact (Nat.dvd_add_iff_right (dvd_refl (d + 2))).symm

/-- Clean g2 entry: divisor `d+2`, span `d+r+3`, arbitrary right-aligned budget. -/
def phaseCfg (d r s : ℕ) : Multi.Cfg 34 2 :=
  cfg 2 (ones (d + 2) ++ 0 :: (ones s ++ [0])) (ones (r + 1) ++ [0])

/-- An entire legal divisor phase preserves the fixed source span and saturates the budget on a hit. -/
theorem trial_step (d r s : ℕ) :
    Goes (phaseCfg d (r + 1) s)
      (phaseCfg (d + 1) r (if d + 2 ∣ d + r + 4 then s - (d + 2) else s)) := by
  refine (start_trial d r (ones s ++ [0]) []).trans machine ?_
  obtain ⟨a, b, hlen, hmod, hr⟩ := pointer_run r 1 d 0 (ones s ++ [0]) [] (by omega) rfl
  simp only [Nat.zero_add] at hmod hr
  have he : 1 + d + 1 = d + 2 := by omega
  rw [he] at hmod
  refine hr.trans machine ?_
  by_cases hd : d + 2 ∣ d + r + 4
  · have hz := Nat.mod_eq_zero_of_dvd ((trial_dvd_iff d r).mp hd)
    have hb : b = 0 := by
      by_contra hb
      rw [hz, Nat.mod_eq_of_lt (by omega : a + 1 < d + 2)] at hmod
      omega
    subst b
    have ha : a = d + 1 := by omega
    subst a
    refine (finish_zero (d + 1) r s [] []).trans machine ?_
    have h := sub_run (d + 2) r s [] []
    simp only [phaseCfg, if_pos hd]
    convert h using 1
    blank34
  · have hb : b ≠ 0 := by
      intro hb
      have ha : a = d + 1 := by omega
      rw [ha, Nat.mod_self] at hmod
      exact hd ((trial_dvd_iff d r).mpr (Nat.dvd_of_mod_eq_zero hmod))
    obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have h := finish_nonzero a b r (ones s ++ [0]) []
    have he' : a + b + 3 = d + 1 + 2 := by omega
    simpa only [phaseCfg, if_neg hd, he'] using h

end BBRank.OddPerfect34
