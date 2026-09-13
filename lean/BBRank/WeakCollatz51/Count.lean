import BBRank.WeakCollatz51.Compare

/-! Counter semantics. `c` counts actual cells, not a marker-adjusted value. A fresh round has `n + 1` counter cells, and COUNT tests for exhaustion only after a T step and comparison. Consequently a nonhalting round executes `n + 2` T steps. -/

namespace BBRank.WeakCollatz51

open Multi State

/-- At the V marker, ready to execute a shortcut step. -/
def runCfg (c n v : ℕ) : Cfg 51 2 :=
  cfg D8 (0 :: (ones (n + 1) ++ 0 :: ones c)) (ones (v + 1))

/-- After comparison, on the C/N separator, ready to test/decrement C. -/
def countCfg (c n v : ℕ) : Cfg 51 2 :=
  cfg D3 (ones c) (0 :: (ones (n + 1) ++ 0 :: ones (v + 1)))

/-- Delete exactly one counter cell and return to V's marker. `O5` is reached reading one, so its counter-erasing row is selected. -/
theorem count_more (c n v : ℕ) :
    Reach (countCfg (c + 1) n v) (runCfg c n v) := by
  let R := 0 :: (ones (n + 1) ++ 0 :: ones (v + 1))
  have h1 := goL (q := D3) (q' := D4) (a := 0) (w := 0) (by row)
    (ones c ++ [0]) (ones (n + 1) ++ 0 :: ones (v + 1)) 1
  have h2 := enter_scanL (q := D4) (q' := D4b) (a := 1) (w := 1) (x := 1)
    (by row) (by row) c [] R 0
  have h3 := goR (q := D4b) (q' := O5) (a := 0) (w := 0) (by row) [] (ones c ++ 1 :: R)
  have h4 := goR (q := O5) (q' := D6) (a := 1) (w := 0) (by row) [0] (ones c ++ R)
  have h5 := scanR (q := D6) (a := 1) (by row) c [0, 0] R
  have h6 := goR (q := D6) (q' := D7) (a := 0) (w := 0) (by row)
    (ones c ++ [0, 0]) (ones (n + 1) ++ 0 :: ones (v + 1))
  have h7 := scanR (q := D7) (a := 1) (by row) (n + 1)
    (0 :: (ones c ++ [0, 0])) (0 :: ones (v + 1))
  have h8 := goR (q := D7) (q' := D8) (a := 0) (w := 0) (by row)
    (ones (n + 1) ++ 0 :: (ones c ++ [0, 0])) (ones (v + 1))
  have h := ((((((h1.trans h2).trans h3).trans (by simpa only [rep_cons] using h4)).trans h5).trans h6).trans h7).trans h8
  have h' : Reach (cfg D3 (ones (c + 1) ++ zeros 1) R)
      (cfg D8 ((0 :: (ones (n + 1) ++ 0 :: ones c)) ++ zeros 2) (ones (v + 1))) := by
    simpa only [ones, zeros, List.replicate_succ, List.replicate_zero, List.nil_append,
      List.cons_append, List.append_assoc, R] using h
  simpa only [cfg_left_blanks, countCfg, runCfg, R] using h'

/-- Exhaustion goes to NR without another decrement. -/
theorem count_zero (n v : ℕ) :
    Reach (countCfg 0 n v) (cfg NR [0] (0 :: (ones (n + 1) ++ 0 :: ones (v + 1)))) := by
  have h1 := goL (q := D3) (q' := D4) (a := 0) (w := 0) (by row)
    [] (ones (n + 1) ++ 0 :: ones (v + 1)) 0
  have h2 := goR (q := D4) (q' := NR) (a := 0) (w := 0) (by row)
    [] (0 :: (ones (n + 1) ++ 0 :: ones (v + 1)))
  have h := h1.trans h2
  change Reach (cfg D3 (zeros 1) _) _ at h
  simpa only [cfg_left_zeros, countCfg, List.replicate_zero] using h

/-- One nonhalting shortcut iteration with a nonempty counter. -/
theorem iteration_more (c n v : ℕ) (hv : 0 < v) (hne : BBRank.WeakCollatz.T v ≠ n) :
    Reach (runCfg (c + 1) n v) (runCfg c n (BBRank.WeakCollatz.T v)) := by
  have h1 := value_step v hv (ones (n + 1) ++ 0 :: ones (c + 1))
  have h2 := compare_ne n (BBRank.WeakCollatz.T v) hne (ones (c + 1))
  exact (h1.trans h2).trans (count_more c n _)

/-- A matching iterate halts, independently of the remaining counter. -/
theorem iteration_hit (c n v : ℕ) (hv : 0 < v) (heq : BBRank.WeakCollatz.T v = n) :
    ∃ t, steps M51.machine t (some (runCfg c n v)) = none := by
  obtain ⟨a, ha⟩ := value_step v hv (ones (n + 1) ++ 0 :: ones c)
  obtain ⟨b, hb⟩ := compare_equal n (ones c)
  refine ⟨b + a, ?_⟩
  rw [steps_add, show runCfg c n v = cfg D8 (0 :: (ones (n + 1) ++ 0 :: ones c)) (ones (v + 1)) from rfl, ha, heq, hb]

end BBRank.WeakCollatz51
