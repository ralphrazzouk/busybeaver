import BBRank.Giuga82.Macros

/-! Unbounded cyclic modular passes on the actual MOD rows. The untouched right context includes either value of the phase marker. -/
namespace BBRank.Giuga82
open Turing Multi
open M82 (machine)

/-- Move a nonzero ring pointer left, preserving every surrounding cell. -/
theorem mod_pointer_pred (p t : ℕ) (L R : List Bit) :
    Goes (cfg 56 (0 :: L) (ones (p + 1) ++ 0 :: (ones t ++ 0 :: R)))
      (lcfg 60 L (0 :: (ones p ++ 0 :: (ones (t + 1) ++ 0 :: R)))) := by
  refine (scanR 56 1 (by row82) (p + 1) _ _).trans machine ?_
  change Goes (lcfg 56 (0 :: (ones (p + 1) ++ 0 :: L)) (ones t ++ 0 :: R)) _
  lstep82 57 1
  simp only [ones, List.replicate_succ, List.cons_append]
  lstep82 59 0
  change Goes (lcfg 59 (ones p ++ 0 :: L) (0 :: (ones (t + 1) ++ 0 :: R))) _
  refine (scanL 59 1 (by row82) p _ _).trans machine ?_
  lstep82 60 0
  done82

/-- Wrap also works for a one-cell ring; CLEAR_N/1 is the M_LAST overlay. -/
theorem mod_pointer_wrap (t : ℕ) (L R : List Bit) :
    Goes (cfg 56 (0 :: L) (0 :: (ones t ++ 0 :: R)))
      (lcfg 60 L (0 :: (ones t ++ 0 :: 0 :: R))) := by
  change Goes (lcfg 56 (0 :: 0 :: L) (ones t ++ 0 :: R)) _
  lstep82 57 1
  rstep82 58 0
  change Goes (cfg 58 (0 :: L) (ones (t + 1) ++ 0 :: R)) _
  refine (scanR 58 1 (by row82) (t + 1) _ _).trans machine ?_
  change Goes (lcfg 58 (0 :: (ones (t + 1) ++ 0 :: L)) R) _
  lstep82 28 0
  simp only [ones, List.replicate_succ, List.cons_append]
  lstep82 59 0
  refine (scanL 59 1 (by row82) t _ _).trans machine ?_
  lstep82 60 0
  done82

/-- MOD entry with `a` quotient cells visited and `b` still to visit. -/
def modCfg (a b n p t : ℕ) (L R : List Bit) : Multi.Cfg 82 2 :=
  cfg 53 (ones a ++ 0 :: L)
    (ones b ++ 0 :: (ones n ++ 0 :: (ones p ++ 0 :: (ones t ++ 0 :: R))))

theorem mod_tick_pred (a b n p t : ℕ) (L R : List Bit) :
    Goes (modCfg a (b + 1) n (p + 1) t L R) (modCfg (a + 1) b n p (t + 1) L R) := by
  unfold modCfg
  simp only [ones, List.replicate_succ, List.cons_append]
  rstep82 54 0
  refine (scanR 54 1 (by row82) b _ _).trans machine ?_
  rstep82 55 0
  refine (scanR 55 1 (by row82) n _ _).trans machine ?_
  rstep82 56 0
  refine (mod_pointer_pred p t _ _).trans machine ?_
  refine (scanL 60 1 (by row82) n _ _).trans machine ?_
  lstep82 61 0
  refine (scanL 61 1 (by row82) b _ _).trans machine ?_
  rstep82 53 1
  simpa only [ones, List.replicate_succ, List.cons_append, replicate_cons] using
    (ReachesM.refl machine (cfg 53 (1 :: (ones a ++ 0 :: L))
      (ones b ++ 0 :: (ones n ++ 0 :: (ones p ++ 0 :: (ones (t + 1) ++ 0 :: R))))))

theorem mod_tick_wrap (a b n t : ℕ) (L R : List Bit) :
    Goes (modCfg a (b + 1) n 0 t L R) (modCfg (a + 1) b n t 0 L R) := by
  unfold modCfg
  simp only [ones, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
  rstep82 54 0
  refine (scanR 54 1 (by row82) b _ _).trans machine ?_
  rstep82 55 0
  refine (scanR 55 1 (by row82) n _ _).trans machine ?_
  rstep82 56 0
  refine (mod_pointer_wrap t _ _).trans machine ?_
  refine (scanL 60 1 (by row82) n _ _).trans machine ?_
  lstep82 61 0
  refine (scanL 61 1 (by row82) b _ _).trans machine ?_
  rstep82 53 1
  simpa only [ones, List.replicate_succ, List.cons_append, replicate_cons] using
    (ReachesM.refl machine (cfg 53 (1 :: (ones a ++ 0 :: L))
      (ones b ++ 0 :: (ones n ++ 0 :: (ones t ++ 0 :: 0 :: R)))))

/-- Cyclic predecessor on a ring, ported from OddPerfect43.Count. -/
def rotate : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, t => (p, t)
  | b + 1, 0, t => rotate b t 0
  | b + 1, p + 1, t => rotate b p (t + 1)

theorem mod_run (b a n p t : ℕ) (L R : List Bit) :
    Goes (modCfg a b n p t L R)
      (cfg 63 (0 :: (ones n ++ 0 :: (ones (a + b) ++ 0 :: L)))
        (ones (rotate b p t).1 ++ 0 :: (ones (rotate b p t).2 ++ 0 :: R))) := by
  induction b generalizing a p t with
  | zero =>
    simp only [modCfg, rotate, Nat.add_zero, List.replicate_zero, List.nil_append]
    rstep82 62 0
    refine (scanR 62 1 (by row82) n _ _).trans machine ?_
    rstep82 63 0
    done82
  | succ b ih =>
    cases p with
    | zero =>
      have h := (mod_tick_wrap a b n t L R).trans machine (ih (a + 1) t 0)
      simpa only [rotate, Nat.add_assoc, Nat.add_comm 1 b] using h
    | succ p =>
      have h := (mod_tick_pred a b n p t L R).trans machine (ih (a + 1) p (t + 1))
      simpa only [rotate, Nat.add_assoc, Nat.add_comm 1 b] using h

private theorem mod_succ_congr {x y d : ℕ} (h : x % d = y % d) :
    (x + 1) % d = (y + 1) % d := by rw [Nat.add_mod x, Nat.add_mod y, h]

theorem rotate_spec (b p t : ℕ) :
    (rotate b p t).1 + (rotate b p t).2 = p + t ∧
      ((rotate b p t).1 + b) % (p + t + 1) = p % (p + t + 1) := by
  induction b generalizing p t with
  | zero => simp [rotate]
  | succ b ih =>
    cases p with
    | zero =>
      obtain ⟨hlen, hmod⟩ := ih t 0
      constructor
      · simpa [rotate] using hlen
      · have h := mod_succ_congr hmod
        simpa [rotate, Nat.add_assoc] using h
    | succ p =>
      obtain ⟨hlen, hmod⟩ := ih p (t + 1)
      constructor
      · simpa [rotate, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlen
      · have h := mod_succ_congr hmod
        simpa [rotate, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem rotate_zero_iff_dvd (b t : ℕ) : (rotate b 0 t).1 = 0 ↔ t + 1 ∣ b := by
  obtain ⟨hlen, hmod⟩ := rotate_spec b 0 t
  simp only [Nat.zero_add, Nat.zero_mod] at hlen hmod
  constructor
  · intro h
    rw [h, Nat.zero_add] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  · intro h
    have hb : b % (t + 1) = 0 := Nat.mod_eq_zero_of_dvd h
    have hp : (rotate b 0 t).1 < t + 1 := by omega
    rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp] at hmod
    exact hmod

/-- Both Q and N, and the optional phase marker in R, are unchanged by the whole pass. -/
theorem mod_divisibility (x n t : ℕ) (L R : List Bit) :
    ∃ p u, p + u = t ∧ (p = 0 ↔ t + 1 ∣ x) ∧
      Goes (modCfg 0 x n 0 t L R)
        (cfg 63 (0 :: (ones n ++ 0 :: (ones x ++ 0 :: L)))
          (ones p ++ 0 :: (ones u ++ 0 :: R))) := by
  refine ⟨(rotate x 0 t).1, (rotate x 0 t).2, ?_, rotate_zero_iff_dvd x t, ?_⟩
  · simpa using (rotate_spec x 0 t).1
  · simpa using mod_run x 0 n 0 t L R

end BBRank.Giuga82
