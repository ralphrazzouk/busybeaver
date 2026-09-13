import BBRank.OddPerfect43.Macros

/-!
# COUNT on the merged 43-state table

A counter is `1^p 0 1^t 0`: one pointer at index `p`, followed by `t` cells and the external separator. Its modulus is `p + t + 1`. The arbitrary contexts in these theorems make preservation of the accumulator and all other tape cells explicit.
-/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

macro "rstep" q:num w:num : tactic =>
  `(tactic| refine (goR (q' := $q) (w := $w) _ _ (by row)).trans machine ?_)
macro "lstep" q:num w:num : tactic =>
  `(tactic| refine (goL (q' := $q) (w := $w) _ _ (by row)).trans machine ?_)
macro "done_run" : tactic => `(tactic| exact ReachesM.refl machine _)

/-- Moving a nonzero pointer left by one preserves both tape contexts. -/
theorem pointer_pred (p t : ℕ) (L R : List Bit) :
    Goes (cfg 3 (0 :: L) (ones (p + 1) ++ 0 :: (ones t ++ 0 :: R)))
      (lcfg 7 L (0 :: (ones p ++ 0 :: (ones (t + 1) ++ 0 :: R)))) := by
  refine (scanR 3 1 (by row) (p + 1) _ _).trans machine ?_
  change Goes (lcfg 3 (0 :: (ones (p + 1) ++ 0 :: L)) (ones t ++ 0 :: R)) _
  lstep 4 1
  simp only [ones, List.replicate_succ, List.cons_append]
  lstep 6 0
  change Goes (lcfg 6 (ones p ++ 0 :: L) (0 :: (ones (t + 1) ++ 0 :: R))) _
  refine (scanL 6 1 (by row) p _ _).trans machine ?_
  lstep 7 0
  done_run

/-- Wrapping a zero pointer uses only the `1` branch of merged state 10 (`WR2`). -/
theorem pointer_wrap (t : ℕ) (L R : List Bit) :
    Goes (cfg 3 (0 :: L) (0 :: (ones t ++ 0 :: R)))
      (lcfg 7 L (0 :: (ones t ++ 0 :: 0 :: R))) := by
  change Goes (lcfg 3 (0 :: 0 :: L) (ones t ++ 0 :: R)) _
  lstep 4 1
  rstep 5 0
  change Goes (cfg 5 (0 :: L) (ones (t + 1) ++ 0 :: R)) _
  refine (scanR 5 1 (by row) (t + 1) _ _).trans machine ?_
  change Goes (lcfg 5 (0 :: (ones (t + 1) ++ 0 :: L)) R) _
  lstep 10 0
  simp only [ones, List.replicate_succ, List.cons_append]
  lstep 6 0
  refine (scanL 6 1 (by row) t _ _).trans machine ?_
  lstep 7 0
  done_run

/-- The tape layout at `A`: `a` source cells already visited, `b` left to visit. -/
def countCfg (a b p t : ℕ) (L R : List Bit) : Multi.Cfg 43 2 :=
  cfg 1 (ones a ++ 0 :: L) (ones b ++ 0 :: (ones p ++ 0 :: (ones t ++ 0 :: R)))

/-- One travelling-hole cycle, without wrap; the source cell is restored. -/
theorem count_tick_pred (a b p t : ℕ) (L R : List Bit) :
    Goes (countCfg a (b + 1) (p + 1) t L R) (countCfg (a + 1) b p (t + 1) L R) := by
  unfold countCfg
  simp only [ones, List.replicate_succ, List.cons_append]
  rstep 2 0
  refine (scanR 2 1 (by row) b _ _).trans machine ?_
  rstep 3 0
  refine (pointer_pred p t _ _).trans machine ?_
  refine (scanL 7 1 (by row) b _ _).trans machine ?_
  rstep 1 1
  simpa only [ones, List.replicate_succ, List.cons_append, replicate_cons] using
    (ReachesM.refl machine (cfg 1 (1 :: (ones a ++ 0 :: L))
      (ones b ++ 0 :: (ones p ++ 0 :: (ones (t + 1) ++ 0 :: R)))))

/-- One travelling-hole cycle with wrap, also valid for modulus one. -/
theorem count_tick_wrap (a b t : ℕ) (L R : List Bit) :
    Goes (countCfg a (b + 1) 0 t L R) (countCfg (a + 1) b t 0 L R) := by
  unfold countCfg
  simp only [ones, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
  rstep 2 0
  refine (scanR 2 1 (by row) b _ _).trans machine ?_
  rstep 3 0
  refine (pointer_wrap t _ _).trans machine ?_
  refine (scanL 7 1 (by row) b _ _).trans machine ?_
  rstep 1 1
  simpa only [ones, List.replicate_succ, List.cons_append, replicate_cons] using
    (ReachesM.refl machine (cfg 1 (1 :: (ones a ++ 0 :: L))
      (ones b ++ 0 :: (ones t ++ 0 :: 0 :: R))))

/-- Repeated cyclic predecessor, retaining the number of cells after the pointer. -/
def rotate : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, t => (p, t)
  | b + 1, 0, t => rotate b t 0
  | b + 1, p + 1, t => rotate b p (t + 1)

/-- An entire COUNT pass for arbitrary source length and arbitrary initial pointer. -/
theorem count_run (b a p t : ℕ) (L R : List Bit) :
    Goes (countCfg a b p t L R)
      (cfg 8 (0 :: (ones (a + b) ++ 0 :: L))
        (ones (rotate b p t).1 ++ 0 :: (ones (rotate b p t).2 ++ 0 :: R))) := by
  induction b generalizing a p t with
  | zero =>
    simpa only [countCfg, rotate, Nat.add_zero, List.replicate_zero, List.nil_append] using
      goR (ones a ++ 0 :: L) (ones p ++ 0 :: (ones t ++ 0 :: R)) (q := 1) (q' := 8)
        (a := 0) (w := 0) (by row)
  | succ b ih =>
    cases p with
    | zero =>
      have h := (count_tick_wrap a b t L R).trans machine (ih (a + 1) t 0)
      simpa only [rotate, Nat.add_assoc, Nat.add_comm 1 b] using h
    | succ p =>
      have h := (count_tick_pred a b p t L R).trans machine (ih (a + 1) p (t + 1))
      simpa only [rotate, Nat.add_assoc, Nat.add_comm 1 b] using h

private theorem mod_succ_congr {x y d : ℕ} (h : x % d = y % d) :
    (x + 1) % d = (y + 1) % d := by rw [Nat.add_mod x, Nat.add_mod y, h]

/-- COUNT preserves the modulus, and its pointer is the cyclic negative of the number of visits. -/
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

/-- Starting at pointer zero, EXAMINE sees pointer zero exactly for divisors of the source length. -/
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

/-- Machine-level divisibility test: the whole source is restored, the counter length is preserved, and the next state is EXAMINE. -/
theorem count_divisibility (n t : ℕ) (L R : List Bit) :
    ∃ p u, p + u = t ∧ (p = 0 ↔ t + 1 ∣ n) ∧
      Goes (countCfg 0 n 0 t L R)
        (cfg 8 (0 :: (ones n ++ 0 :: L)) (ones p ++ 0 :: (ones u ++ 0 :: R))) := by
  refine ⟨(rotate n 0 t).1, (rotate n 0 t).2, ?_, rotate_zero_iff_dvd n t, ?_⟩
  · simpa using (rotate_spec n 0 t).1
  · simpa using count_run n 0 0 t L R

end BBRank.OddPerfect43
