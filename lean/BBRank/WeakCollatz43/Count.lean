import BBRank.WeakCollatz43.Compare

/-! Persistent capacity, counted before comparison. `c` is the remaining comparison budget and `u` the occupied suffix length; total capacity is c + u + 1, including the guard. -/

namespace BBRank.WeakCollatz43

open Multi State BBRank.WeakCollatz

/-- Nearest-first capacity interval and its persistent sentinel. -/
def cap (c u : ℕ) : Bits := ones u ++ (zeros (c + 1) ++ [1])

def runCfg (c u n v : ℕ) : Cfg 43 2 :=
  cfg O5 (0 :: (ones (n + 1) ++ 0 :: cap c u)) (ones (v + 1))

def countCfg (c u n v : ℕ) : Cfg 43 2 :=
  cfg CI3 (cap c u) (0 :: (ones (n + 1) ++ 0 :: ones (v + 1)))

/-- Move from arithmetic's actual separator endpoint to the capacity boundary. -/
theorem count_enter (c u n v : ℕ) :
    Reach (cfg CI1 (ones (n + 1) ++ 0 :: cap c u) (0 :: ones (v + 1))) (countCfg c u n v) :=
  enter_scanL (q := CI1) (q' := CI3) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) (n + 1) (cap c u) (ones (v + 1)) 0

/-- Scan the occupied suffix; the guard guarantees a zero before the sentinel. -/
theorem count_seek (c u n v : ℕ) :
    Reach (countCfg c u n v)
      (cfg D4 (zeros c ++ [1]) (0 :: (ones u ++ 0 :: (ones (n + 1) ++ 0 :: ones (v + 1))))) := by
  exact enter_scanL (q := CI3) (q' := D4) (a := 0) (w := 0) (x := 1)
    (by row43) (by row43) u (zeros c ++ [1]) (ones (n + 1) ++ 0 :: ones (v + 1)) 0

/-- Consume exactly one comparison zero, preserving total capacity and both value blocks. -/
theorem count_more (c u n v : ℕ) :
    Reach (countCfg (c + 1) u n v)
      (cfg CI4 (0 :: cap c (u + 1)) (ones (n + 1) ++ 0 :: ones (v + 1))) := by
  let R := ones (n + 1) ++ 0 :: ones (v + 1)
  have h1 := count_seek (c + 1) u n v
  have h2 := goL (q := D4) (q' := CT) (a := 0) (w := 1) (by row43)
    (zeros c ++ [1]) (ones u ++ 0 :: R) 0
  have h3 := goR (q := CT) (q' := D6) (a := 0) (w := 0) (by row43)
    (zeros c ++ [1]) (1 :: (ones u ++ 0 :: R))
  have h4 := scanR (q := D6) (a := 1) (by row43) (u + 1) (zeros (c + 1) ++ [1]) (0 :: R)
  have h5 := goR (q := D6) (q' := CI4) (a := 0) (w := 0) (by row43)
    (cap c (u + 1)) R
  exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- Consuming the guard enters CT on the sentinel, never comparison. -/
theorem count_zero (u n v : ℕ) :
    Reach (countCfg 0 u n v)
      (cfg CT [] (1 :: (ones (u + 1) ++ 0 :: (ones (n + 1) ++ 0 :: ones (v + 1))))) := by
  have h1 := count_seek 0 u n v
  have h2 := goL (q := D4) (q' := CT) (a := 0) (w := 1) (by row43)
    [] (ones u ++ 0 :: (ones (n + 1) ++ 0 :: ones (v + 1))) 1
  exact h1.trans h2

/-- One positive-budget unequal iteration: T, then COUNT, then comparison. -/
theorem iteration_more (c u n v : ℕ) (hv : 0 < v) (hne : T v ≠ n) :
    Reach (runCfg (c + 1) u n v) (runCfg c (u + 1) n (T v)) := by
  have h1 := value_step v hv (ones (n + 1) ++ 0 :: cap (c + 1) u)
  exact ((h1.trans (count_enter (c + 1) u n (T v))).trans (count_more c u n (T v))).trans
    (compare_ne n (T v) (T_pos hv) hne (cap c (u + 1)))

/-- Only a positive comparison budget can detect equality. -/
theorem iteration_hit (c u n v : ℕ) (hv : 0 < v) (he : T v = n) :
    ∃ t, steps M43.machine t (some (runCfg (c + 1) u n v)) = none := by
  have h1 := value_step v hv (ones (n + 1) ++ 0 :: cap (c + 1) u)
  have h := (h1.trans (count_enter (c + 1) u n (T v))).trans (count_more c u n (T v))
  rw [he] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := compare_equal n (cap c (u + 1))
  exact ⟨s + t, by rw [steps_add, runCfg, ht, hs]⟩

end BBRank.WeakCollatz43
