import BBRank.WeakCollatz43.Rows
import BBRank.WeakCollatz.Program

/-! Unbounded unary arithmetic for the actual machine: consume pairs, and implement the odd branch by a travelling-hole copy. -/

namespace BBRank.WeakCollatz43

open Multi State

/-- Erase a pair, append one to the accumulator, and erase the next first cell. The arbitrary tail `R` and left context `L` are preserved. -/
theorem pair_unit (g : ℕ) (L R : Bits) :
    Reach (cfg V2 (zeros (g + 1) ++ 1 :: L) (1 :: 1 :: R))
      (cfg V2 (zeros (g + 2) ++ 1 :: 1 :: L) R) := by
  have h1 := goR (q := V2) (q' := V2b) (a := 1) (w := 0) (by row43)
    (zeros (g + 1) ++ 1 :: L) (1 :: R)
  have h2 := goL (q := V2b) (q' := V3) (a := 1) (w := 1) (by row43)
    (zeros (g + 1) ++ 1 :: L) R 0
  have h3 := scanL_stop (q := V3) (a := 0) (by row43) (g + 1) L (1 :: R) 1
  have h4 := goR (q := V3) (q' := V3b) (a := 1) (w := 1) (by row43)
    L (zeros (g + 2) ++ 1 :: R)
  have h5 := goR (q := V3b) (q' := V4) (a := 0) (w := 1) (by row43)
    (1 :: L) (zeros (g + 1) ++ 1 :: R)
  have h6 := scanR (q := V4) (a := 0) (by row43) (g + 1) (1 :: 1 :: L) (1 :: R)
  have h7 := goR (q := V4) (q' := V2) (a := 1) (w := 0) (by row43)
    (zeros (g + 1) ++ 1 :: 1 :: L) R
  simpa only [List.replicate_succ, List.cons_append] using
    (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7

/-- The pair loop invariant, for arbitrarily many pairs. -/
theorem pairs (m g : ℕ) (L R : Bits) :
    Reach (cfg V2 (zeros (g + 1) ++ 1 :: L) (ones (2 * m) ++ R))
      (cfg V2 (zeros (g + m + 1) ++ ones (m + 1) ++ L) R) := by
  induction m generalizing g L with
  | zero => simpa using Reach.refl (cfg V2 (zeros (g + 1) ++ 1 :: L) R)
  | succ m ih =>
    have h1 := pair_unit g L (ones (2 * m) ++ R)
    have h2 := ih (g + 1) (1 :: L)
    have e : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [e]
    simp only [ones, zeros, List.replicate_succ, List.cons_append]
    simpa only [ones, zeros, List.replicate_succ, List.cons_append, rep_cons,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, List.append_assoc] using h1.trans h2

/-- Six actual steps implement the even return on 1000, without reading either frame. -/
theorem even_frame (L R : Bits) :
    Reach (cfg E1 L (1 :: 0 :: 0 :: 0 :: R)) (cfg CI1 L (1 :: 1 :: 0 :: 0 :: R)) := by
  have h1 := goR (q := E1) (q' := O7) (a := 1) (w := 1) (by row43) L (0 :: 0 :: 0 :: R)
  have h2 := goR (q := O7) (q' := O2) (a := 0) (w := 1) (by row43) (1 :: L) (0 :: 0 :: R)
  have h3 := goR (q := O2) (q' := O9) (a := 0) (w := 1) (by row43) (1 :: 1 :: L) (0 :: R)
  have h4 := goL (q := O9) (q' := V3b) (a := 0) (w := 0) (by row43) (1 :: 1 :: L) R 1
  have h5 := goL (q := V3b) (q' := CI1) (a := 1) (w := 0) (by row43) (1 :: L) (0 :: R) 1
  have h6 := goL (q := CI1) (q' := CI1) (a := 1) (w := 1) (by row43) L (0 :: 0 :: R) 1
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6

/-- Pair erasure supplies the three trailing blanks required by the even return. -/
theorem even_finish (g : ℕ) (L : Bits) :
    Reach (cfg V2 (zeros (g + 1) ++ 1 :: L) [1])
      (cfg CI1 L [1, 1]) := by
  have h1 := goR (q := V2) (q' := V2b) (a := 1) (w := 0) (by row43)
    (zeros (g + 1) ++ 1 :: L) []
  have h2 := goL (q := V2b) (q' := E1) (a := 0) (w := 0) (by row43)
    (zeros (g + 1) ++ 1 :: L) [] 0
  have h3 := scanL_stop (q := E1) (a := 0) (by row43) (g + 1) L [0] 1
  have h := (h1.trans (by simpa using h2)).trans h3
  have e : zeros (g + 2) ++ [0] = zeros (g + 3) := by
    simpa only [List.replicate_one] using (List.replicate_add (g + 2) 1 (0 : Fin 2)).symm
  rw [e] at h
  have h4 := even_frame L (zeros g)
  have he : cfg E1 L (1 :: zeros (g + 3)) = cfg E1 L (1 :: 0 :: 0 :: 0 :: zeros g) := by rfl
  rw [he] at h
  have hf : cfg CI1 L (1 :: 1 :: 0 :: 0 :: zeros g) = cfg CI1 L [1, 1] := cfg_blanks CI1 L [1, 1] (g + 2)
  exact h.trans (hf ▸ h4)

/-- Copy one source cell twice to the right of the gap, and move the source hole right. In particular `O5` is entered on zero, never its value-entry branch. -/
theorem odd_copy_unit (d u c : ℕ) (L : Bits) :
    Reach (cfg O2 (ones d ++ 0 :: L) (1 :: (ones u ++ 0 :: ones c)))
      (cfg O2 (ones (d + 1) ++ 0 :: L) (ones u ++ 0 :: ones (c + 2))) := by
  let A := ones d ++ 0 :: L
  let B := ones u ++ 0 :: A
  have h1 := goR (q := O2) (q' := O3) (a := 1) (w := 0) (by row43) A (ones u ++ 0 :: ones c)
  have h2 := scanR (q := O3) (a := 1) (by row43) u (0 :: A) (0 :: ones c)
  have h3 := goR (q := O3) (q' := O4) (a := 0) (w := 0) (by row43) B (ones c)
  have h4 := scanR (q := O4) (a := 1) (by row43) c (0 :: B) []
  have h5 := goR (q := O4) (q' := O5) (a := 0) (w := 1) (by row43) (ones c ++ 0 :: B) [0]
  have h6 := goL (q := O5) (q' := O6) (a := 0) (w := 1) (by row43) (ones c ++ 0 :: B) [] 1
  have h7 := scanL_stop (q := O6) (a := 1) (by row43) c B [1] 0
  have h8 := enter_scanL (q := O6) (q' := O7) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) u A (ones (c + 2)) 0
  have h9 := goR (q := O7) (q' := O2) (a := 0) (w := 1) (by row43) A (ones u ++ 0 :: ones (c + 2))
  have ec : ones (c + 1) ++ [1] = ones (c + 2) := by
    simpa only [List.replicate_one] using (List.replicate_add (c + 1) 1 (1 : Fin 2)).symm
  have h := (((((((h1.trans h2).trans h3).trans (by simpa using h4)).trans
    (by simpa using h5)).trans h6).trans h7).trans (by simpa only [ec, B] using h8)).trans h9
  simpa only [A, ones, List.replicate_succ, List.cons_append] using h

/-- Complete the travelling-hole copy for an arbitrary source length. -/
theorem odd_copy (m d c : ℕ) (L : Bits) :
    Reach (cfg O2 (ones d ++ 0 :: L) (ones m ++ 0 :: ones c))
      (cfg O2 (ones (d + m) ++ 0 :: L) (0 :: ones (c + 2 * m))) := by
  induction m generalizing d c with
  | zero => simpa using Reach.refl (cfg O2 (ones d ++ 0 :: L) (0 :: ones c))
  | succ m ih =>
    have h1 := odd_copy_unit d m c L
    have h2 := ih (d + 1) (c + 2)
    have ed : d + 1 + m = d + (m + 1) := by omega
    have ec : c + 2 + 2 * m = c + 2 * (m + 1) := by omega
    rw [ed, ec] at h2
    simpa only [ones, List.replicate_succ, List.cons_append] using h1.trans h2

/-- Return to the start of the odd branch's source block after pair erasure. -/
theorem odd_enter (g t : ℕ) (L : Bits) :
    Reach (cfg V2 (zeros (g + 1) ++ ones (t + 1) ++ 0 :: L) [])
      (cfg O2 (0 :: L) (ones (t + 1))) := by
  have h1 := goL (q := V2) (q' := OA) (a := 0) (w := 0) (by row43)
    (zeros g ++ 1 :: (ones t ++ 0 :: L)) [] 0
  have h2 := scanL_stop (q := OA) (a := 0) (by row43) g (ones t ++ 0 :: L) [0] 1
  have h3 := enter_scanL (q := OA) (q' := OB) (a := 1) (w := 1) (x := 1)
    (by row43) (by row43) t L (zeros (g + 1) ++ [0]) 0
  have h4 := goR (q := OB) (q' := O2) (a := 0) (w := 0) (by row43)
    L (ones t ++ 1 :: (zeros (g + 1) ++ [0]))
  have h := ((h1.trans h2).trans h3).trans h4
  have ez : zeros (g + 1) ++ [0] = zeros (g + 2) := by
    simpa only [List.replicate_one] using (List.replicate_add (g + 1) 1 (0 : Fin 2)).symm
  rw [ez, rep_cons] at h
  change Reach _ (cfg O2 (0 :: L) (ones (t + 1) ++ zeros (g + 2))) at h
  rw [cfg_blanks] at h
  simpa only [zeros, ones, List.replicate_succ, List.cons_append, List.append_assoc, cfg_zero_nil] using h

private theorem ones_merge (a b : ℕ) (R : Bits) :
    ones a ++ (ones b ++ R) = ones (a + b) ++ R := by
  simp only [ones, List.replicate_add, List.append_assoc]

/-- Fill the copy gap and erase the final one. The merged `V3b`/`O9b` state is reached on one. -/
theorem odd_close (d c : ℕ) (L : Bits) :
    Reach (cfg O2 (ones d ++ 0 :: L) (0 :: ones (c + 2)))
      (cfg CI1 L (0 :: ones (c + d + 2))) := by
  have h1 := goR (q := O2) (q' := O9) (a := 0) (w := 1) (by row43)
    (ones d ++ 0 :: L) (ones (c + 2))
  have h2 := scanR (q := O9) (a := 1) (by row43) (c + 2) (1 :: (ones d ++ 0 :: L)) []
  have h3 := goL (q := O9) (q' := V3b) (a := 0) (w := 0) (by row43)
    (ones (c + d + 2) ++ 0 :: L) [] 1
  have h4 := goL (q := V3b) (q' := CI1) (a := 1) (w := 0) (by row43)
    (ones (c + d + 1) ++ 0 :: L) [0] 1
  have h5 := scanL_stop (q := CI1) (a := 1) (by row43) (c + d + 1) L [0, 0] 0
  have e : ones (c + 2) ++ 1 :: (ones d ++ 0 :: L) = 1 :: (ones (c + d + 2) ++ 0 :: L) := by
    change ones (c + 2) ++ (ones (d + 1) ++ 0 :: L) = ones (c + d + 2 + 1) ++ 0 :: L
    rw [ones_merge, show c + 2 + (d + 1) = c + d + 2 + 1 by omega]
  have h := (((h1.trans (by simpa using h2)).trans (by simpa only [e, cfg_zero_nil] using h3)).trans h4).trans h5
  change Reach _ (cfg CI1 L ((0 :: ones (c + d + 2)) ++ zeros 2)) at h
  rw [cfg_blanks] at h
  exact h

/-- A complete even shortcut step, ending on the N/V separator before COUNT. -/
theorem value_even (m : ℕ) (L : Bits) :
    Reach (cfg O5 (0 :: L) (ones (2 * (m + 1) + 1)))
      (cfg CI1 L (0 :: ones (m + 2))) := by
  have h1 := goR (q := O5) (q' := V4) (a := 1) (w := 1) (by row43)
    (0 :: L) (1 :: (ones (2 * m) ++ [1]))

  have h2' := goR (q := V4) (q' := V2) (a := 1) (w := 0) (by row43)
    (1 :: 0 :: L) (ones (2 * m) ++ [1])
  have h3 := pairs m 0 (0 :: L) [1]
  have h4 := even_finish m (ones m ++ 0 :: L)
  have h5 := scanL_stop (q := CI1) (a := 1) (by row43) m L [1] 0
  have h := (((h1.trans h2').trans (by simpa only [Nat.zero_add, ones, zeros, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append, List.append_assoc] using h3)).trans h4).trans h5
  have ei : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
  have eo : ones (m + 1) ++ [1] = ones (m + 2) := by
    simpa only [List.replicate_one] using (List.replicate_add (m + 1) 1 (1 : Fin 2)).symm
  rw [eo] at h
  simpa only [ei, ones, List.replicate_succ, List.cons_append, List.append_nil, rep_cons] using h

/-- A complete odd shortcut step, including the unbounded two-copy loop. -/
theorem value_odd (m : ℕ) (L : Bits) :
    Reach (cfg O5 (0 :: L) (ones (2 * m + 2)))
      (cfg CI1 L (0 :: ones (3 * m + 3))) := by
  have h1 := goR (q := O5) (q' := V4) (a := 1) (w := 1) (by row43)
    (0 :: L) (1 :: ones (2 * m))
  have h2 := goR (q := V4) (q' := V2) (a := 1) (w := 0) (by row43)
    (1 :: 0 :: L) (ones (2 * m))
  have h3 := pairs m 0 (0 :: L) []
  have h4 := odd_enter m m L
  have h5 := odd_copy (m + 1) 0 0 L
  have h6 := odd_close (m + 1) (2 * m) L
  have h := ((((h1.trans h2).trans (by simpa using h3)).trans h4).trans
    (by simpa only [Nat.zero_add, List.replicate_zero, List.nil_append,
      show [0] = zeros 1 from rfl, cfg_blanks] using h5)).trans
    (by simpa only [show 2 * (m + 1) = 2 * m + 2 by omega] using h6)
  simpa only [show 2 * m + (m + 1) + 2 = 3 * m + 3 by omega,
    ones, List.replicate_succ, List.cons_append] using h

/-- The actual 43-state machine implements the shortcut Collatz map on every positive value, preserving an arbitrary left context. -/
theorem value_step (v : ℕ) (hv : 0 < v) (L : Bits) :
    Reach (cfg O5 (0 :: L) (ones (v + 1)))
      (cfg CI1 L (0 :: ones (BBRank.WeakCollatz.T v + 1))) := by
  rcases Nat.mod_two_eq_zero_or_one v with he | ho
  · have hv2 : 0 < v / 2 := by omega
    obtain ⟨m, hm⟩ : ∃ m, v / 2 = m + 1 := ⟨v / 2 - 1, by omega⟩
    have ev : v = 2 * (m + 1) := by omega
    have et : BBRank.WeakCollatz.T v = m + 1 := by simp [BBRank.WeakCollatz.T, he, hm]
    rw [et, ev]
    exact value_even m L
  · have ev : v = 2 * (v / 2) + 1 := by omega
    have et : BBRank.WeakCollatz.T v = 3 * (v / 2) + 2 := by
      simp only [BBRank.WeakCollatz.T, ho, Nat.one_ne_zero, ↓reduceIte]
      omega
    rw [et]
    have ei : v + 1 = 2 * (v / 2) + 2 := by omega
    rw [ei]
    exact value_odd (v / 2) L

end BBRank.WeakCollatz43
