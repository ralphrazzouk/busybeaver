import BBRank.Giuga82.Modulo
import BBRank.Giuga82.Tape

/-! Division uses its own ring-return path. Only wraps append Q cells; every travelling source hole is restored. -/
namespace BBRank.Giuga82
open Turing Multi
open M82 (machine)

theorem div_pointer_pred (p t : ℕ) (L R : List Bit) :
    Goes (cfg 12 (0 :: L) (ones (p + 1) ++ 0 :: (ones t ++ 0 :: R)))
      (lcfg 16 L (0 :: (ones p ++ 0 :: (ones (t + 1) ++ 0 :: R)))) := by
  refine (scanR 12 1 (by row82) (p + 1) _ _).trans machine ?_
  change Goes (lcfg 12 (0 :: (ones (p + 1) ++ 0 :: L)) (ones t ++ 0 :: R)) _
  lstep82 13 1
  simp only [ones, List.replicate_succ, List.cons_append]
  lstep82 15 0
  change Goes (lcfg 15 (ones p ++ 0 :: L) (0 :: (ones (t + 1) ++ 0 :: R))) _
  refine (scanL 15 1 (by row82) p _ _).trans machine ?_
  lstep82 16 0
  done82

/-- The wrap path writes one fresh quotient cell, restores the source hole, and returns to DIV. -/
theorem div_wrap (a b q t : ℕ) (L R : List Bit) :
    Goes (cfg 12 (0 :: (ones b ++ 0 :: (ones a ++ 0 :: (ones q ++ 0 :: L))))
        (0 :: (ones t ++ 0 :: R)))
      (cfg 10 (ones (a + 1) ++ 0 :: (ones (q + 1) ++ L))
        (ones b ++ 0 :: (ones t ++ 0 :: 0 :: R))) := by
  change Goes (lcfg 12 (0 :: 0 :: (ones b ++ 0 :: (ones a ++ 0 :: (ones q ++ 0 :: L)))) (ones t ++ 0 :: R)) _
  lstep82 13 1
  rstep82 14 0
  change Goes (cfg 14 _ (ones (t + 1) ++ 0 :: R)) _
  refine (scanR 14 1 (by row82) (t + 1) _ _).trans machine ?_
  change Goes (lcfg 14 (0 :: (ones (t + 1) ++ 0 :: (ones b ++ 0 :: (ones a ++ 0 :: (ones q ++ 0 :: L))))) R) _
  lstep82 8 0
  change Goes (lcfg 8 (1 :: (ones t ++ 0 :: (ones b ++ 0 :: (ones a ++ 0 :: (ones q ++ 0 :: L))))) (0 :: R)) _
  lstep82 17 0
  refine (scanL 17 1 (by row82) t _ _).trans machine ?_
  lstep82 18 0
  refine (scanL 18 1 (by row82) b _ _).trans machine ?_
  lstep82 19 0
  refine (scanL 19 1 (by row82) a _ _).trans machine ?_
  lstep82 20 0
  refine (scanL 20 1 (by row82) q _ _).trans machine ?_
  rstep82 21 1
  refine (scanR 21 1 (by row82) q _ _).trans machine ?_
  rstep82 22 0
  refine (scanR 22 1 (by row82) a _ _).trans machine ?_
  rstep82 10 1
  simp only [ones_cons]
  done82

def divWork (a b q p t : ℕ) (R : List Bit) : Multi.Cfg 82 2 :=
  cfg 10 (ones a ++ 0 :: (ones q ++ [0]))
    (ones b ++ 0 :: (ones p ++ 0 :: (ones t ++ 0 :: R)))

theorem div_tick_pred (a b q p t : ℕ) (R : List Bit) :
    Goes (divWork a (b + 1) q (p + 1) t R) (divWork (a + 1) b q p (t + 1) R) := by
  unfold divWork
  simp only [ones, List.replicate_succ, List.cons_append]
  rstep82 11 0
  refine (scanR 11 1 (by row82) b _ _).trans machine ?_
  rstep82 12 0
  refine (div_pointer_pred p t _ _).trans machine ?_
  refine (scanL 16 1 (by row82) b _ _).trans machine ?_
  rstep82 10 1
  simpa only [ones, List.replicate_succ, List.cons_append, replicate_cons] using
    (ReachesM.refl machine (cfg 10 (1 :: (ones a ++ 0 :: (ones q ++ [0])))
      (ones b ++ 0 :: (ones p ++ 0 :: (ones (t + 1) ++ 0 :: R)))))

theorem div_tick_wrap (a b q t : ℕ) (R : List Bit) :
    Goes (divWork a (b + 1) q 0 t R) (divWork (a + 1) b (q + 1) t 0 R) := by
  unfold divWork
  simp only [ones, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
  rstep82 11 0
  refine (scanR 11 1 (by row82) b _ _).trans machine ?_
  rstep82 12 0
  have h := div_wrap a b q t [0] R
  convert h using 1
  blank82

def wraps : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | b + 1, 0, t => wraps b t 0 + 1
  | b + 1, p + 1, t => wraps b p (t + 1)

theorem div_run (b a q p t : ℕ) (R : List Bit) :
    Goes (divWork a b q p t R)
      (cfg 23 (0 :: (ones (a + b) ++ 0 :: (ones (q + wraps b p t) ++ [0])))
        (ones (rotate b p t).1 ++ 0 :: (ones (rotate b p t).2 ++ 0 :: R))) := by
  induction b generalizing a q p t with
  | zero =>
    simpa only [divWork, rotate, wraps, Nat.add_zero, List.replicate_zero, List.nil_append] using
      goR (ones a ++ 0 :: (ones q ++ [0])) (ones p ++ 0 :: (ones t ++ 0 :: R))
        (q := 10) (q' := 23) (a := 0) (w := 0) (by row82)
  | succ b ih =>
    cases p with
    | zero =>
      have h := (div_tick_wrap a b q t R).trans machine (ih (a + 1) (q + 1) t 0)
      simpa only [rotate, wraps, Nat.add_assoc, Nat.add_comm 1 b, Nat.add_comm 1 (wraps b t 0)] using h
    | succ p =>
      have h := (div_tick_pred a b q p t R).trans machine (ih (a + 1) q p (t + 1))
      simpa only [rotate, wraps, Nat.add_assoc, Nat.add_comm 1 b] using h

/-- This exact conservation law distinguishes ceiling division from floor division. -/
theorem wraps_spec (b p t : ℕ) :
    (p + t + 1) * wraps b p t + p = b + (rotate b p t).1 := by
  induction b generalizing p t with
  | zero => simp [wraps, rotate]
  | succ b ih =>
    cases p with
    | zero =>
      have h := ih t 0
      simp only [Nat.add_zero] at h
      simp only [wraps, rotate, Nat.zero_add, Nat.add_zero]
      nlinarith
    | succ p =>
      have h := ih p (t + 1)
      simp only [wraps, rotate]
      convert congrArg (· + 1) h using 1 <;> ring

theorem wraps_exact (b t : ℕ) (hd : t + 1 ∣ b) : wraps b 0 t = b / (t + 1) := by
  have hp := (rotate_zero_iff_dvd b t).mpr hd
  have h := wraps_spec b 0 t
  simp only [Nat.zero_add, Nat.add_zero, hp] at h
  calc
    wraps b 0 t = ((t + 1) * wraps b 0 t) / (t + 1) := (Nat.mul_div_right _ (by omega)).symm
    _ = b / (t + 1) := by rw [h]

/-- The wrap counter is ceiling division, not floor division on nondivisible inputs. -/
theorem wraps_ceiling (b t : ℕ) : wraps b 0 t = (b + t) / (t + 1) := by
  have hs := wraps_spec b 0 t
  have hl := (rotate_spec b 0 t).1
  simp only [Nat.zero_add, Nat.add_zero] at hs hl
  have he : b + t = (t - (rotate b 0 t).1) + (t + 1) * wraps b 0 t := by omega
  rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- A complete division test, for all lengths and all divisors, including d > n. -/
theorem div_divisibility (n t : ℕ) (R : List Bit) :
    ∃ p u q, p + u = t ∧ (p = 0 ↔ t + 1 ∣ n) ∧
      (t + 1) * q = n + p ∧
      (p = 0 → q = n / (t + 1)) ∧
      Goes (divWork 0 n 0 0 t R)
        (cfg 23 (0 :: (ones n ++ 0 :: (ones q ++ [0])))
          (ones p ++ 0 :: (ones u ++ 0 :: R))) := by
  refine ⟨(rotate n 0 t).1, (rotate n 0 t).2, wraps n 0 t, ?_, rotate_zero_iff_dvd n t, ?_, ?_, ?_⟩
  · simpa using (rotate_spec n 0 t).1
  · simpa using wraps_spec n 0 t
  · intro hp
    exact wraps_exact n t ((rotate_zero_iff_dvd n t).mp hp)
  · simpa using div_run n 0 0 0 t R

end BBRank.Giuga82
