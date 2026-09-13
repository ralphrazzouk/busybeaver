import BBRank.WeakCollatz51.Count

/-! NEXT: increment N, erase V, and copy N into both C and V by a travelling hole. -/

namespace BBRank.WeakCollatz51

open Multi State

def nextCfg (d u c v : ℕ) : Cfg 51 2 :=
  cfg NF (ones d ++ 0 :: ones c) (ones u ++ 0 :: ones v)

/-- Increment N and erase the old V, for arbitrary lengths. -/
theorem next_prepare (n v : ℕ) :
    Reach (cfg NR [0] (0 :: (ones (n + 1) ++ 0 :: ones (v + 1)))) (nextCfg 0 (n + 2) 0 0) := by
  have h1 := goR (q := NR) (q' := NR) (a := 0) (w := 0) (by row) [0] (ones (n + 1) ++ 0 :: ones (v + 1))
  have h2 := goR (q := NR) (q' := NA) (a := 1) (w := 1) (by row) [0, 0] (ones n ++ 0 :: ones (v + 1))
  have h3 := scanR (q := NA) (a := 1) (by row) n [1, 0, 0] (0 :: ones (v + 1))
  have h4 := goR (q := NA) (q' := NC) (a := 0) (w := 1) (by row) (ones n ++ [1, 0, 0]) (ones (v + 1))
  have h5 := sweepR (q := NC) (a := 1) (w := 0) (by row) (v + 1) (ones (n + 2) ++ [0, 0]) []
  have h6 := enter_scanL (q := NC) (q' := ND) (a := 0) (w := 0) (x := 0)
    (by row) (by row) (v + 1) (ones (n + 1) ++ [0, 0]) [] 1
  have h7 := enter_scanL (q := ND) (q' := NE) (a := 1) (w := 1) (x := 1)
    (by row) (by row) (n + 1) [0] (zeros (v + 1) ++ [0]) 0
  have h8 := goR (q := NE) (q' := NF) (a := 0) (w := 0) (by row) [0]
    (ones (n + 1) ++ 1 :: (zeros (v + 1) ++ [0]))
  have h := ((((((h1.trans h2).trans h3).trans h4).trans
    (by simpa only [ones, List.replicate_succ, List.cons_append, rep_cons, List.append_nil] using h5)).trans
    (by simpa only [cfg_zero_nil] using h6)).trans h7).trans h8
  have e : ones (n + 1) ++ 1 :: (zeros (v + 1) ++ [0]) = ones (n + 2) ++ zeros (v + 2) := by
    simp only [rep_cons, ones, zeros, List.replicate_succ, List.replicate_add,
      List.replicate_one, List.cons_append, List.append_assoc, rep_cons, List.append_nil]
  rw [e, cfg_blanks] at h
  have hl : cfg NF [0, 0] (ones (n + 2)) = cfg NF [0] (ones (n + 2)) := by
    change cfg NF ([0] ++ zeros 1) _ = _
    rw [cfg_left_blanks]
  rw [hl] at h
  simpa only [nextCfg, List.replicate_zero, List.nil_append, show [0] = zeros 1 from rfl, cfg_blanks] using h

/-- One source cell is copied to C and V, preserving N. -/
theorem next_copy_unit (d u c v : ℕ) :
    Reach (nextCfg d (u + 1) c v) (nextCfg (d + 1) u (c + 1) (v + 1)) := by
  let A := ones d ++ 0 :: ones c
  let B := ones u ++ 0 :: A
  have h1 := goR (q := NF) (q' := NG) (a := 1) (w := 0) (by row) A (ones u ++ 0 :: ones v)
  have h2 := scanR (q := NG) (a := 1) (by row) u (0 :: A) (0 :: ones v)
  have h3 := goR (q := NG) (q' := NI) (a := 0) (w := 0) (by row) B (ones v)
  have h4 := scanR (q := NI) (a := 1) (by row) v (0 :: B) []
  have h5 := enter_scanL (q := NI) (q' := NJ) (a := 0) (w := 1) (x := 1)
    (by row) (by row) v B [] 0
  have h6 := enter_scanL (q := NJ) (q' := NK) (a := 0) (w := 0) (x := 1)
    (by row) (by row) u A (ones v ++ [1]) 0
  have h7 := enter_scanL (q := NK) (q' := NL) (a := 0) (w := 0) (x := 1)
    (by row) (by row) d (ones c) (ones u ++ 0 :: (ones v ++ [1])) 0
  let R := ones d ++ 0 :: (ones u ++ 0 :: (ones v ++ [1]))
  have h8 := enter_scanL (q := NL) (q' := NM) (a := 0) (w := 0) (x := 1)
    (by row) (by row) c [] R 0
  have h9 := goR (q := NM) (q' := NN) (a := 0) (w := 1) (by row) [] (ones c ++ 0 :: R)
  have h10 := scanR (q := NN) (a := 1) (by row) c [1] (0 :: R)
  have h11 := goR (q := NN) (q' := NO) (a := 0) (w := 0) (by row) (ones c ++ [1]) R
  have h12 := scanR (q := NO) (a := 1) (by row) d (0 :: (ones c ++ [1])) (0 :: (ones u ++ 0 :: (ones v ++ [1])))
  have h13 := goR (q := NO) (q' := NF) (a := 0) (w := 1) (by row)
    (ones d ++ 0 :: (ones c ++ [1])) (ones u ++ 0 :: (ones v ++ [1]))
  have h8' : Reach (cfg NL (ones c) (0 :: R)) (cfg NM [] (0 :: (ones c ++ 0 :: R))) := by
    simpa only [show [0] = zeros 1 from rfl, cfg_left_blanks] using h8
  have h := (((((((((((h1.trans h2).trans h3).trans (by simpa only [List.append_nil] using h4)).trans
    (by simpa only [cfg_zero_nil] using h5)).trans h6).trans h7).trans h8').trans h9).trans h10).trans h11).trans h12).trans h13
  simpa only [nextCfg, A, ones, List.replicate_succ, List.cons_append, rep_cons, List.append_nil] using h

/-- Copy the entire remaining source, of any length. -/
theorem next_copy (m d c v : ℕ) :
    Reach (nextCfg d m c v) (nextCfg (d + m) 0 (c + m) (v + m)) := by
  induction m generalizing d c v with
  | zero => simpa using Reach.refl (nextCfg d 0 c v)
  | succ m ih =>
    have h1 := next_copy_unit d m c v
    have h2 := ih (d + 1) (c + 1) (v + 1)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1.trans h2

/-- A completed next-round copy reenters the arithmetic macro. -/
theorem next_close (n : ℕ) : Reach (nextCfg (n + 2) 0 (n + 2) (n + 2)) (runCfg (n + 2) (n + 1) (n + 1)) :=
  goR (q := NF) (q' := D8) (a := 0) (w := 0) (by row) _ _

/-- Full NEXT semantics from an empty counter. -/
theorem next_round (n v : ℕ) : Reach (countCfg 0 n v) (runCfg (n + 2) (n + 1) (n + 1)) := by
  have h1 := count_zero n v
  have h2 := next_prepare n v
  have h3 := next_copy (n + 2) 0 0 0
  exact ((h1.trans h2).trans (by simpa only [Nat.zero_add] using h3)).trans (next_close n)

end BBRank.WeakCollatz51
