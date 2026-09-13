import BBRank.WeakCollatz43.Count

/-! Reset grows the persistent interval once and copies N only into V. The five-state source-hole loop preserves an arbitrary left frame. -/

namespace BBRank.WeakCollatz43

open Multi State BBRank.WeakCollatz

def nextCfg (d u v : ℕ) (C : Bits) : Cfg 43 2 :=
  cfg NF (ones d ++ 0 :: C) (ones u ++ 0 :: ones v)

/-- Increment N and erase old V, leaving the capacity frame unchanged. -/
theorem next_prepare (n v : ℕ) (C : Bits) :
    Reach (cfg NA (0 :: C) (ones (n + 1) ++ 0 :: ones (v + 1))) (nextCfg 0 (n + 2) 0 C) := by
  have h1 := scanR (q := NA) (a := 1) (by row43) (n + 1) (0 :: C) (0 :: ones (v + 1))
  have h2 := goR (q := NA) (q' := NC) (a := 0) (w := 1) (by row43)
    (ones (n + 1) ++ 0 :: C) (ones (v + 1))
  have h3 := sweepR (q := NC) (a := 1) (w := 0) (by row43) (v + 1) (ones (n + 2) ++ 0 :: C) []
  have h4 := enter_scanL (q := NC) (q' := ND) (a := 0) (w := 0) (x := 0)
    (by row43) (by row43) (v + 1) (ones (n + 1) ++ 0 :: C) [] 1
  have h5 := enter_scanL (q := ND) (q' := NE) (a := 1) (w := 1) (x := 1)
    (by row43) (by row43) (n + 1) C (zeros (v + 1) ++ [0]) 0
  have h6 := goR (q := NE) (q' := NF) (a := 0) (w := 0) (by row43) C
    (ones (n + 1) ++ 1 :: (zeros (v + 1) ++ [0]))
  have h := ((((h1.trans h2).trans (by simpa only [List.append_nil] using h3)).trans
    (by simpa only [cfg_zero_nil] using h4)).trans h5).trans h6
  have e : ones (n + 1) ++ 1 :: (zeros (v + 1) ++ [0]) = ones (n + 2) ++ zeros (v + 2) := by
    simp only [rep_cons, ones, zeros, List.replicate_succ, List.replicate_add,
      List.replicate_one, List.cons_append, List.append_assoc, rep_cons, List.append_nil]
  rw [e, cfg_blanks] at h
  simpa only [nextCfg, List.replicate_zero, List.nil_append, show [0] = zeros 1 from rfl, cfg_blanks] using h

/-- Copy one source cell to V, then fill the hole without visiting capacity. -/
theorem next_copy_unit (d u v : ℕ) (C : Bits) :
    Reach (nextCfg d (u + 1) v C) (nextCfg (d + 1) u (v + 1) C) := by
  let A := ones d ++ 0 :: C
  let B := ones u ++ 0 :: A
  have h1 := goR (q := NF) (q' := NG) (a := 1) (w := 0) (by row43) A (ones u ++ 0 :: ones v)
  have h2 := scanR (q := NG) (a := 1) (by row43) u (0 :: A) (0 :: ones v)
  have h3 := goR (q := NG) (q' := NI) (a := 0) (w := 0) (by row43) B (ones v)
  have h4 := scanR (q := NI) (a := 1) (by row43) v (0 :: B) []
  have h5 := enter_scanL (q := NI) (q' := NJ) (a := 0) (w := 1) (x := 1)
    (by row43) (by row43) v B [] 0
  have h6 := enter_scanL (q := NJ) (q' := NK) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) u A (ones v ++ [1]) 0
  have h7 := goR (q := NK) (q' := NF) (a := 0) (w := 1) (by row43) A (ones u ++ 0 :: (ones v ++ [1]))
  have h := (((((h1.trans h2).trans h3).trans (by simpa only [List.append_nil] using h4)).trans
    (by simpa only [cfg_zero_nil] using h5)).trans h6).trans h7
  simpa only [nextCfg, A, ones, List.replicate_succ, List.cons_append, rep_cons, List.append_nil] using h

/-- The source-hole invariant for arbitrarily long N. -/
theorem next_copy (m d v : ℕ) (C : Bits) :
    Reach (nextCfg d m v C) (nextCfg (d + m) 0 (v + m) C) := by
  induction m generalizing d v with
  | zero => simpa using Reach.refl (nextCfg d 0 v C)
  | succ m ih =>
    have h1 := next_copy_unit d m v C
    have h2 := ih (d + 1) (v + 1)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1.trans h2

/-- Move the sentinel left once and clear the whole old capacity. -/
theorem reset_capacity (u n v : ℕ) :
    Reach (cfg CT [] (1 :: (ones (u + 1) ++ 0 :: (ones (n + 1) ++ 0 :: ones (v + 1)))))
      (cfg NA (0 :: cap (u + 1) 0) (ones (n + 1) ++ 0 :: ones (v + 1))) := by
  let R := ones (n + 1) ++ 0 :: ones (v + 1)
  have h1 := goL (q := CT) (q' := CS) (a := 1) (w := 1) (by row43)
    [] (ones (u + 1) ++ 0 :: R) 0
  have h2 := goR (q := CS) (q' := CE) (a := 0) (w := 1) (by row43)
    [] (1 :: (ones (u + 1) ++ 0 :: R))
  have h3 := sweepR (q := CE) (a := 1) (w := 0) (by row43) (u + 2) [1] (0 :: R)
  have h4 := goR (q := CE) (q' := NA) (a := 0) (w := 0) (by row43)
    (zeros (u + 2) ++ [1]) R
  have h1' : Reach (cfg CT [] (1 :: (ones (u + 1) ++ 0 :: R)))
      (cfg CS [] (0 :: 1 :: (ones (u + 1) ++ 0 :: R))) := by
    simpa only [show [0] = zeros 1 from rfl, cfg_left_zeros] using h1
  exact ((h1'.trans h2).trans h3).trans h4

/-- The guard resets for every old value, including equality with N; no comparison is used. -/
theorem next_round (u n v : ℕ) :
    Reach (countCfg 0 u n v) (runCfg (u + 1) 0 (n + 1) (n + 1)) := by
  have h1 := count_zero u n v
  have h2 := reset_capacity u n v
  have h3 := next_prepare n v (cap (u + 1) 0)
  have h4 := next_copy (n + 2) 0 0 (cap (u + 1) 0)
  have h5 := goR (q := NF) (q' := O5) (a := 0) (w := 0) (by row43)
    (ones (n + 2) ++ 0 :: cap (u + 1) 0) (ones (n + 2))
  exact (((h1.trans h2).trans h3).trans (by simpa only [Nat.zero_add] using h4)).trans h5

/-- One T evaluation on the exhausted budget, followed by an unconditional reset. -/
theorem iteration_zero (u n v : ℕ) (hv : 0 < v) :
    Reach (runCfg 0 u n v) (runCfg (u + 1) 0 (n + 1) (n + 1)) := by
  have h1 := value_step v hv (ones (n + 1) ++ 0 :: cap 0 u)
  exact (h1.trans (count_enter 0 u n (T v))).trans (next_round u n (T v))

end BBRank.WeakCollatz43
