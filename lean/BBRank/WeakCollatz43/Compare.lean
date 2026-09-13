import BBRank.WeakCollatz43.Halve

/-! Symbolic comparison by travelling holes. `d` cells have been matched, and `n`/`v` cells remain after the two holes. -/

namespace BBRank.WeakCollatz43

open Multi State

def compareCfg (d n v : ℕ) (C : Bits) : Cfg 43 2 :=
  cfg Q2 (ones d ++ 0 :: C) (0 :: (ones n ++ 0 :: (ones d ++ 0 :: ones v)))

/-- Comparison starts only after COUNT, on N's intact marker. -/
theorem compare_enter (n v : ℕ) (C : Bits) :
    Reach (cfg CI4 (0 :: C) (ones (n + 1) ++ 0 :: ones (v + 1))) (compareCfg 0 n v C) := by
  have h3 := goR (q := CI4) (q' := CI5) (a := 1) (w := 0) (by row43)
    (0 :: C) (ones n ++ 0 :: ones (v + 1))
  have h4 := scanR (q := CI5) (a := 1) (by row43) n (0 :: 0 :: C) (0 :: ones (v + 1))
  have h5 := goR (q := CI5) (q' := Q7) (a := 0) (w := 0) (by row43)
    (ones n ++ 0 :: 0 :: C) (ones (v + 1))
  have h6 := goL (q := Q7) (q' := Q8) (a := 1) (w := 0) (by row43)
    (ones n ++ 0 :: 0 :: C) (ones v) 0
  have h7 := enter_scanL (q := Q8) (q' := Q2) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) n (0 :: C) (0 :: ones v) 0
  exact (((h3.trans h4).trans h5).trans h6).trans h7

/-- Advance both holes once, preserving the full N and V blocks. -/
theorem compare_unit (d n v : ℕ) (C : Bits) :
    Reach (compareCfg d (n + 1) (v + 1) C) (compareCfg (d + 1) n v C) := by
  let A := ones d ++ 0 :: C
  let B := ones n ++ 0 :: 1 :: A
  have h1 := goR (q := Q2) (q' := Q3) (a := 0) (w := 1) (by row43)
    A (ones (n + 1) ++ 0 :: (ones d ++ 0 :: ones (v + 1)))
  have h2 := goR (q := Q3) (q' := Q4) (a := 1) (w := 0) (by row43)
    (1 :: A) (ones n ++ 0 :: (ones d ++ 0 :: ones (v + 1)))
  have h3 := scanR (q := Q4) (a := 1) (by row43) n (0 :: 1 :: A) (0 :: (ones d ++ 0 :: ones (v + 1)))
  have h4 := goR (q := Q4) (q' := Q6) (a := 0) (w := 0) (by row43)
    B (ones d ++ 0 :: ones (v + 1))
  have h5 := scanR (q := Q6) (a := 1) (by row43) d (0 :: B) (0 :: ones (v + 1))
  have h6 := goR (q := Q6) (q' := Q7) (a := 0) (w := 1) (by row43)
    (ones d ++ 0 :: B) (ones (v + 1))
  have h7 := enter_scanL (q := Q7) (q' := Q8) (a := 1) (w := 0) (x := 1)
    (by row43) (by row43) (d + 1) B (ones v) 0
  have h8 := enter_scanL (q := Q8) (q' := Q2) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) n (1 :: A) (ones (d + 1) ++ 0 :: ones v) 0
  have h := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
  simpa only [compareCfg, A, ones, List.replicate_succ, List.cons_append] using h

/-- Match arbitrarily many cells, not merely a sampled comparison. -/
theorem compare_many (m d n v : ℕ) (C : Bits) :
    Reach (compareCfg d (n + m) (v + m) C) (compareCfg (d + m) n v C) := by
  induction m generalizing d with
  | zero => simpa using Reach.refl (compareCfg d n v C)
  | succ m ih =>
    have h1 := compare_unit d (n + m) (v + m) C
    have h2 := ih (d + 1)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1.trans h2

/-- When N is exhausted first, restore its last hole and test the cell after V's hole. -/
theorem compare_ge (d v : ℕ) (C : Bits) :
    Reach (compareCfg d 0 v C)
      (cfg Q6x (ones (d + 1) ++ 0 :: (ones (d + 1) ++ 0 :: C)) (ones v)) := by
  have h1 := goR (q := Q2) (q' := Q3) (a := 0) (w := 1) (by row43)
    (ones d ++ 0 :: C) (0 :: (ones d ++ 0 :: ones v))
  have h2 := goR (q := Q3) (q' := Q5x) (a := 0) (w := 0) (by row43)
    (ones (d + 1) ++ 0 :: C) (ones d ++ 0 :: ones v)
  have h3 := scanR (q := Q5x) (a := 1) (by row43) d
    (0 :: (ones (d + 1) ++ 0 :: C)) (0 :: ones v)
  have h4 := goR (q := Q5x) (q' := Q6x) (a := 0) (w := 1) (by row43)
    (ones d ++ 0 :: (ones (d + 1) ++ 0 :: C)) (ones v)
  exact ((h1.trans h2).trans h3).trans h4

/-- Equal positive values reach the actual undefined transition. -/
theorem compare_equal (n : ℕ) (C : Bits) :
    ∃ t, steps M43.machine t (some (cfg CI4 (0 :: C) (ones (n + 1) ++ 0 :: ones (n + 1)))) = none := by
  have h1 := compare_enter n n C
  have h2 := compare_many n 0 0 0 C
  have h3 := compare_ge n 0 C
  have h := (h1.trans (by simpa using h2)).trans h3
  obtain ⟨t, ht⟩ := h
  refine ⟨1 + t, ?_⟩
  rw [steps_add, ht, steps_succ, steps_zero, Option.some_bind]
  simp [Multi.step, cfg, Turing.Tape.mk₂, Turing.Tape.mk', show M43.machine Q6x 0 = none by row43]

/-- Greater-than returns directly to the value marker; COUNT has already run. -/
theorem compare_gt_finish (d v : ℕ) (C : Bits) :
    Reach (compareCfg d 0 (v + 1) C)
      (cfg O5 (0 :: (ones (d + 1) ++ 0 :: C)) (ones (d + v + 2))) := by
  have h1 := compare_ge d (v + 1) C
  have h2 := enter_scanL (q := Q6x) (q' := D1) (a := 1) (w := 1) (x := 1)
    (by row43) (by row43) (d + 1) (ones (d + 1) ++ 0 :: C) (ones v) 0
  have h3 := goR (q := D1) (q' := O5) (a := 0) (w := 0) (by row43)
    (ones (d + 1) ++ 0 :: C) (ones (d + 1) ++ 1 :: ones v)
  simpa only [ones, List.replicate_add, List.replicate_succ, List.replicate_zero,
    List.nil_append, List.append_nil, List.cons_append, List.append_assoc, rep_cons] using (h1.trans h2).trans h3

/-- Restore a hole with two known ones to its left. Both frames are arbitrary and unread. -/
theorem restore_frame (L R : Bits) :
    Reach (cfg D4 (1 :: 1 :: L) (0 :: R)) (cfg D7 (1 :: 1 :: 1 :: L) R) := by
  have h1 := goL (q := D4) (q' := CT) (a := 0) (w := 1) (by row43) (1 :: L) R 1
  have h2 := goL (q := CT) (q' := CS) (a := 1) (w := 1) (by row43) L (1 :: R) 1
  have h3 := goR (q := CS) (q' := D7) (a := 1) (w := 1) (by row43) L (1 :: 1 :: R)
  have h4 := goR (q := D7) (q' := D7) (a := 1) (w := 1) (by row43) (1 :: L) (1 :: R)
  have h5 := goR (q := D7) (q' := D7) (a := 1) (w := 1) (by row43) (1 :: 1 :: L) R
  exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- Positive matched length selects CT/1 and CS/1, preserving the capacity frame. -/
theorem compare_lt_finish (d n : ℕ) (hd : 1 ≤ d) (C : Bits) :
    Reach (compareCfg d (n + 1) 0 C)
      (cfg O5 (0 :: (ones (d + n + 2) ++ 0 :: C)) (ones (d + 1))) := by
  let A := ones d ++ 0 :: C
  let B := ones n ++ 0 :: 1 :: A
  have h1 := goR (q := Q2) (q' := Q3) (a := 0) (w := 1) (by row43)
    A (ones (n + 1) ++ 0 :: (ones d ++ [0]))
  have h2 := goR (q := Q3) (q' := Q4) (a := 1) (w := 0) (by row43)
    (1 :: A) (ones n ++ 0 :: (ones d ++ [0]))
  have h3 := scanR (q := Q4) (a := 1) (by row43) n (0 :: 1 :: A) (0 :: (ones d ++ [0]))
  have h4 := goR (q := Q4) (q' := Q6) (a := 0) (w := 0) (by row43) B (ones d ++ [0])
  have h5 := scanR (q := Q6) (a := 1) (by row43) d (0 :: B) [0]
  have h6 := goR (q := Q6) (q' := Q7) (a := 0) (w := 1) (by row43) (ones d ++ 0 :: B) []
  have h7 := enter_scanL (q := Q7) (q' := CI3) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) (d + 1) B [] 0
  have h8 := enter_scanL (q := CI3) (q' := D4) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) n (1 :: A) (ones (d + 1) ++ [0]) 0
  have h9 : Reach (cfg D4 (1 :: A) (0 :: (ones n ++ 0 :: (ones (d + 1) ++ [0]))))
      (cfg D7 (1 :: 1 :: A) (ones n ++ 0 :: (ones (d + 1) ++ [0]))) := by
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
    exact restore_frame (ones r ++ 0 :: C) _
  have h10 := scanR (q := D7) (a := 1) (by row43) n (1 :: 1 :: A) (0 :: (ones (d + 1) ++ [0]))
  have h11 := goR (q := D7) (q' := O5) (a := 0) (w := 0) (by row43)
    (ones n ++ 1 :: 1 :: A) (ones (d + 1) ++ [0])
  have h := (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans
    (by simpa only [cfg_zero_nil] using h7)).trans h8).trans h9).trans h10).trans h11
  have e : ones n ++ 1 :: 1 :: A = ones (d + n + 2) ++ 0 :: C := by
    rw [Nat.add_comm d n]
    simp only [A, ones, List.replicate_add, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.append_nil, List.cons_append, List.append_assoc, rep_cons]
  rw [e] at h
  simpa only [compareCfg, A, List.append_nil, show [0] = zeros 1 from rfl, cfg_blanks] using h

/-- Every unequal positive comparison restores the entire tape and returns to O5/1. -/
theorem compare_ne (n v : ℕ) (hv : 1 ≤ v) (hne : v ≠ n) (C : Bits) :
    Reach (cfg CI4 (0 :: C) (ones (n + 1) ++ 0 :: ones (v + 1)))
      (cfg O5 (0 :: (ones (n + 1) ++ 0 :: C)) (ones (v + 1))) := by
  have h1 := compare_enter n v C
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, hr⟩ : ∃ r, n = v + r + 1 := ⟨n - v - 1, by omega⟩
    subst n
    have h2 := compare_many v 0 (r + 1) 0 C
    have h3 := compare_lt_finish v r hv C
    exact (h1.trans (by simpa only [Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2)).trans h3
  · obtain ⟨r, hr⟩ : ∃ r, v = n + r + 1 := ⟨v - n - 1, by omega⟩
    subst v
    have h2 := compare_many n 0 0 (r + 1) C
    have h3 := compare_gt_finish n r C
    exact (h1.trans (by simpa only [Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2)).trans h3

end BBRank.WeakCollatz43
