import BBRank.Zaremba76.Reset

/-! Terminal splits and candidate cleanup. At a split with an empty remainder exactly one work block survives; length one is a success, longer is a failure. A quota failure has two surviving blocks and is counted explicitly. Either route erases the work and the quota, then moves the input separator (`(a, b) ↦ (a - 1, b + 1)`, halting when `a` is exhausted) or merges the input (`(a, b) ↦ (a + b, 1)`), and re-enters the zero-only allocation chain towards `Copy`. Every block length, gap, and context is symbolic. -/
namespace BBRank.Zaremba76
open Turing Multi
open M76 (machine)

/-- Close a run whose two sides agree except for the arithmetic inside block lengths. -/
macro "close76" : tactic => `(tactic| first | done76 | (ring_nf; done76))

theorem lcfg_nil (q : State) (R : List Bit) : lcfg q [] R = cfg q [] (0 :: R) := rfl

theorem cfg_zero_nil (q : State) (R : List Bit) : cfg q [0] R = cfg q [] R :=
  cfg_pad_left q [] R 1

/-- A leftward scan that runs off the left end of the written tape. -/
theorem scanL_nil (q : State) (a : Bit) (h : machine q a = some (q, ⟨.left, a⟩)) (n : ℕ) (R : List Bit) :
    Goes (lcfg q (List.replicate n a) R) (lcfg q [] (List.replicate n a ++ R)) := by
  have := sweepL q a a h n [] R
  rwa [List.append_nil] at this

theorem ones_merge (b a : ℕ) : ones b ++ 1 :: ones (a + 1) = 1 :: 1 :: ones (b + a) := by
  rw [ones_cons, ones_append', show b + 1 + (a + 1) = b + a + 2 by omega]
  rfl

/-- Candidate layout with an explicit right context after the quota. -/
def candCfgR (a b : ℕ) (R : List Bit) : Multi.Cfg 76 2 :=
  cfg 13 [] (ones a ++ 0 :: (ones b ++ 0 :: 0 :: (ones 4 ++ 0 :: R)))

theorem candCfgR_zeros (a b z : ℕ) : candCfgR a b (zeros z) = candCfg a b := by
  unfold candCfgR candCfg
  rw [← cfg_pad_right 13 [] (ones a ++ 0 :: (ones b ++ 0 :: 0 :: ones 4)) (z + 1)]
  simp only [List.append_assoc, List.cons_append, zeros, List.replicate_succ]

/-! ### Erasing the work and the quota -/

/-- `FailErase` on the last cell of the sole remaining work block `1^z`, gap `G+1`, quota `1^(k+1)`: erase the block and the quota, fill the input separator, and land `NextEraseA` on the last `a` cell. -/
theorem fail_tail (a b k G z : ℕ) (R : List Bit) :
    Goes (lcfg 66 (ones z ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp a b))) R)
      (lcfg 8 (ones a) (ones (b + 1) ++ (zeros (k + G + z + 3) ++ R))) := by
  unfold inp
  refine (sweepL 66 1 0 (by row76) z _ _).trans machine ?_
  change Goes (lcfg 66 (0 :: (zeros G ++ (ones (k + 1) ++ (0 :: (ones b ++ 0 :: ones a))))) (zeros z ++ R)) _
  lstep76 67 0
  refine (scanL 67 0 (by row76) G _ _).trans machine ?_
  change Goes (lcfg 67 (1 :: (ones k ++ (0 :: (ones b ++ 0 :: ones a)))) (zeros G ++ 0 :: (zeros z ++ R))) _
  lstep76 68 0
  refine (sweepL 68 1 0 (by row76) k _ _).trans machine ?_
  change Goes (lcfg 68 (0 :: (ones b ++ 0 :: ones a)) (zeros k ++ 0 :: (zeros G ++ 0 :: (zeros z ++ R)))) _
  lstep76 72 0
  refine (scanL 72 1 (by row76) b _ _).trans machine ?_
  change Goes (lcfg 72 (0 :: ones a) (ones b ++ (zeros (k + 1) ++ 0 :: (zeros G ++ 0 :: (zeros z ++ R))))) _
  lstep76 8 1
  simp only [zeros_cons, zeros_append]
  change Goes (lcfg 8 (ones a) (ones (b + 1) ++ (zeros _ ++ R))) _
  close76

/-- `SuccessErase` on the last cell of the sole surviving block `1^z`: erase it and the quota, merge the input into `1^(a+b+1) 0 1`, and enter `InitQ0` on the second quota cell. -/
theorem success_tail (a b k G z : ℕ) (R : List Bit) :
    Goes (lcfg 69 (ones z ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp (a + 1) b))) R)
      (cfg 44 (0 :: (ones 1 ++ 0 :: ones (b + a + 1))) (zeros (k + G + z + 1) ++ R)) := by
  unfold inp
  refine (sweepL 69 1 0 (by row76) z _ _).trans machine ?_
  change Goes (lcfg 69 (0 :: (zeros G ++ (ones (k + 1) ++ (0 :: (ones b ++ 0 :: ones (a + 1)))))) (zeros z ++ R)) _
  lstep76 70 0
  refine (scanL 70 0 (by row76) G _ _).trans machine ?_
  change Goes (lcfg 70 (1 :: (ones k ++ (0 :: (ones b ++ 0 :: ones (a + 1))))) (zeros G ++ 0 :: (zeros z ++ R))) _
  lstep76 71 0
  refine (sweepL 71 1 0 (by row76) k _ _).trans machine ?_
  change Goes (lcfg 71 (0 :: (ones b ++ 0 :: ones (a + 1))) (zeros k ++ 0 :: (zeros G ++ 0 :: (zeros z ++ R)))) _
  lstep76 74 0
  refine (scanL 74 1 (by row76) b _ _).trans machine ?_
  change Goes (lcfg 74 (0 :: ones (a + 1)) (ones b ++ 0 :: (zeros k ++ 0 :: (zeros G ++ 0 :: (zeros z ++ R))))) _
  rstep76 75 1
  refine (scanR 75 1 (by row76) b _ _).trans machine ?_
  change Goes (lcfg 75 (0 :: (ones b ++ 1 :: ones (a + 1))) (zeros k ++ 0 :: (zeros G ++ 0 :: (zeros z ++ R)))) _
  lstep76 34 1
  rw [ones_merge]
  lstep76 2 0
  rstep76 2 1
  rstep76 3 0
  rstep76 3 1
  simp only [zeros_cons]
  change Goes (cfg 3 (1 :: 0 :: 1 :: ones (b + a)) (0 :: (zeros k ++ (zeros (G + 1) ++ (zeros z ++ R))))) _
  rstep76 44 0
  simp only [zeros_append]
  change Goes (cfg 44 (0 :: (ones 1 ++ 0 :: ones (b + a + 1))) (zeros _ ++ R)) _
  close76

/-! ### Terminal splits -/

/-- Left split with an empty remainder and a surviving block of length one: success. -/
theorem lterminal_success (a b k G : ℕ) (R : List Bit) :
    Goes (LsplitCfg (ones (k + 1) ++ inp (a + 1) b) (G + 1) 1 0 R)
      (cfg 44 (0 :: (ones 1 ++ 0 :: ones (b + a + 1))) (zeros (k + G + 4) ++ R)) := by
  unfold LsplitCfg
  change Goes (lcfg 33 (0 :: 0 :: (ones 1 ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp (a + 1) b)))) R) _
  lstep76 34 0
  lstep76 0 0
  change Goes (lcfg 0 (1 :: (zeros (G + 1) ++ (ones (k + 1) ++ inp (a + 1) b))) (0 :: 0 :: R)) _
  lstep76 35 1
  change Goes (lcfg 35 (0 :: (zeros G ++ (ones (k + 1) ++ inp (a + 1) b))) (1 :: 0 :: 0 :: R)) _
  rstep76 69 0
  change Goes (lcfg 69 (ones 1 ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp (a + 1) b))) (0 :: 0 :: R)) _
  refine (success_tail a b k G 1 _).trans machine ?_
  simp only [zeros_cons]
  change Goes (cfg 44 (0 :: (ones 1 ++ 0 :: ones (b + a + 1))) (zeros _ ++ R)) _
  close76

/-- Left split with an empty remainder and a surviving block of length `r + 2`: failure. -/
theorem lterminal_fail (a b k G r : ℕ) (R : List Bit) :
    Goes (LsplitCfg (ones (k + 1) ++ inp a b) (G + 1) (r + 2) 0 R)
      (lcfg 8 (ones a) (ones (b + 1) ++ (zeros (k + G + r + 7) ++ R))) := by
  unfold LsplitCfg
  change Goes (lcfg 33 (0 :: 0 :: (ones (r + 2) ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp a b)))) R) _
  lstep76 34 0
  lstep76 0 0
  change Goes (lcfg 0 (1 :: 1 :: (ones r ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp a b)))) (0 :: 0 :: R)) _
  lstep76 35 1
  rstep76 65 1
  rstep76 65 1
  change Goes (lcfg 65 (0 :: 1 :: 1 :: (ones r ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp a b)))) (0 :: R)) _
  lstep76 66 0
  change Goes (lcfg 66 (ones (r + 2) ++ (zeros (G + 1) ++ (ones (k + 1) ++ inp a b))) (0 :: 0 :: R)) _
  refine (fail_tail a b k G (r + 2) _).trans machine ?_
  simp only [zeros_cons]
  change Goes (lcfg 8 (ones a) (ones (b + 1) ++ (zeros _ ++ R))) _
  close76

/-- Right split with an empty left block and a surviving block of length one: success. -/
theorem rterminal_success (a b k G : ℕ) (R : List Bit) :
    Goes (RsplitCfg (ones (k + 1) ++ inp (a + 1) b) (G + 1) 0 1 R)
      (cfg 44 (0 :: (ones 1 ++ 0 :: ones (b + a + 1))) (zeros (k + G + 4) ++ R)) := by
  unfold RsplitCfg
  change Goes (lcfg 43 (0 :: (zeros G ++ (ones (k + 1) ++ inp (a + 1) b))) (0 :: 1 :: 0 :: R)) _
  rstep76 3 0
  rstep76 44 0
  rstep76 45 1
  change Goes (lcfg 45 (0 :: 1 :: 0 :: 0 :: (zeros G ++ (ones (k + 1) ++ inp (a + 1) b))) R) _
  lstep76 69 0
  change Goes (lcfg 69 (ones 1 ++ (zeros (G + 1 + 1) ++ (ones (k + 1) ++ inp (a + 1) b))) (0 :: R)) _
  refine (success_tail a b k (G + 1) 1 _).trans machine ?_
  simp only [zeros_cons]
  change Goes (cfg 44 (0 :: (ones 1 ++ 0 :: ones (b + a + 1))) (zeros _ ++ R)) _
  close76

/-- Right split with an empty left block and a surviving block of length `r + 2`: failure. -/
theorem rterminal_fail (a b k G r : ℕ) (R : List Bit) :
    Goes (RsplitCfg (ones (k + 1) ++ inp a b) (G + 1) 0 (r + 2) R)
      (lcfg 8 (ones a) (ones (b + 1) ++ (zeros (k + G + r + 7) ++ R))) := by
  unfold RsplitCfg
  change Goes (lcfg 43 (0 :: (zeros G ++ (ones (k + 1) ++ inp a b))) (0 :: 1 :: 1 :: (ones r ++ 0 :: R))) _
  rstep76 3 0
  rstep76 44 0
  rstep76 45 1
  rstep76 65 1
  refine (scanR 65 1 (by row76) r _ _).trans machine ?_
  change Goes (lcfg 65 (0 :: (ones r ++ 1 :: 1 :: 0 :: 0 :: (zeros G ++ (ones (k + 1) ++ inp a b)))) R) _
  lstep76 66 0
  simp only [ones_cons]
  change Goes (lcfg 66 (ones (r + 2) ++ (zeros (G + 1 + 1) ++ (ones (k + 1) ++ inp a b))) (0 :: R)) _
  refine (fail_tail a b k (G + 1) (r + 2) _).trans machine ?_
  simp only [zeros_cons]
  change Goes (lcfg 8 (ones a) (ones (b + 1) ++ (zeros _ ++ R))) _
  close76

/-! ### Quota failure -/

/-- `FailAtQ` on the last quota cell after a complete traversal, two positive work blocks `1^(x+1) 0 1^(y+1)` beyond the gap `g+1`: cross and erase both blocks, then run the failure tail. -/
theorem quota_fail (a b g x y : ℕ) (R : List Bit) :
    Goes (cfg 7 (inp a b) (1 :: (zeros (g + 1) ++ (ones (x + 1) ++ 0 :: (ones (y + 1) ++ 0 :: R)))))
      (lcfg 8 (ones a) (ones (b + 1) ++ (zeros (g + x + y + 7) ++ R))) := by
  rstep76 61 1
  refine (scanR 61 0 (by row76) (g + 1) _ _).trans machine ?_
  change Goes (cfg 61 (zeros (g + 1) ++ 1 :: inp a b) (1 :: (ones x ++ 0 :: (ones (y + 1) ++ 0 :: R)))) _
  rstep76 62 1
  refine (scanR 62 1 (by row76) x _ _).trans machine ?_
  rstep76 63 0
  refine (scanR 63 1 (by row76) (y + 1) _ _).trans machine ?_
  change Goes (lcfg 63 (0 :: (ones (y + 1) ++ 0 :: (ones x ++ 1 :: (zeros (g + 1) ++ 1 :: inp a b)))) R) _
  lstep76 64 0
  refine (sweepL 64 1 0 (by row76) (y + 1) _ _).trans machine ?_
  change Goes (lcfg 64 (0 :: (ones x ++ 1 :: (zeros (g + 1) ++ 1 :: inp a b))) (zeros (y + 1) ++ 0 :: R)) _
  lstep76 66 0
  simp only [ones_cons]
  change Goes (lcfg 66 (ones (x + 1) ++ (zeros (g + 1) ++ (ones 1 ++ inp a b))) (0 :: (zeros (y + 1) ++ 0 :: R))) _
  refine (fail_tail a b 0 g (x + 1) _).trans machine ?_
  simp only [zeros_cons, zeros_append]
  change Goes (lcfg 8 (ones a) (ones (b + 1) ++ (zeros _ ++ R))) _
  close76

/-! ### The next candidate -/

/-- `NextEraseA` on the last cell of `1^(a+2)`: erase it, `NextCheck` reads the remaining `a`, and `PrepareA`/`PrepareB` cross the input to `InitQ0` on the first quota cell. The pair becomes `(a + 1, b + 1)`. -/
theorem next_candidate (a b Z : ℕ) (R : List Bit) :
    Goes (lcfg 8 (ones (a + 2)) (ones (b + 1) ++ (zeros (Z + 1) ++ R)))
      (cfg 44 (0 :: (ones (b + 1) ++ 0 :: ones (a + 1))) (zeros Z ++ R)) := by
  change Goes (lcfg 8 (1 :: 1 :: ones a) (ones (b + 1) ++ (zeros (Z + 1) ++ R))) _
  lstep76 73 0
  rstep76 2 1
  rstep76 3 0
  refine (scanR 3 1 (by row76) (b + 1) _ _).trans machine ?_
  change Goes (cfg 3 (ones (b + 1) ++ 0 :: ones (a + 1)) (0 :: (zeros Z ++ R))) _
  rstep76 44 0
  done76

/-- `NextEraseA` on the sole cell of `a = 1`: erase it and `NextCheck` reads the blank left of the input. -/
theorem next_last (R : List Bit) : Goes (lcfg 8 [1] R) (lcfg 73 [] (0 :: R)) :=
  goL [] R (by row76)

/-- The unique halting transition. -/
theorem halt_step (R : List Bit) : Multi.step machine (lcfg 73 [] (0 :: R)) = none := by
  have hm : machine 73 0 = none := (halt_iff 73 0).2 ⟨rfl, rfl⟩
  rw [lcfg_nil]
  simp [Multi.step, cfg, Tape.mk₂, Tape.mk', hm]

/-- From `NextEraseA` on the last `a` cell with `a = 1`, the machine halts in exactly two steps. -/
theorem next_halt (R : List Bit) : steps machine 2 (some (lcfg 8 [1] R)) = none := by
  have h1 : Multi.step machine (lcfg 8 [1] R) = some (lcfg 73 [] (0 :: R)) := stepL [] R (by row76)
  rw [steps_succ, steps_succ, steps_zero, Option.some_bind, h1, Option.some_bind, halt_step]

/-! ### Fresh allocation -/

/-- `InitQ0` on the first quota cell with the input separator clear: allocate `1^4` after the marked cell, return through the input, and start `Copy` on the first `a` cell. Needs six blanks. -/
theorem fresh_alloc (a b e : ℕ) (R : List Bit) :
    Goes (cfg 44 (0 :: (ones b ++ 0 :: ones a)) (zeros (e + 6) ++ R)) (candCfgR a b (zeros e ++ R)) := by
  unfold candCfgR
  have h6 : zeros (e + 6) ++ R = zeros 6 ++ (zeros e ++ R) := by rw [zeros_append, Nat.add_comm 6 e]
  rw [h6]
  refine (alloc_chain _ _).trans machine ?_
  lstep76 11 0
  refine (scanL 11 1 (by row76) b _ _).trans machine ?_
  change Goes (lcfg 11 (0 :: ones a) (ones b ++ 0 :: 0 :: (ones 4 ++ 0 :: (zeros e ++ R)))) _
  lstep76 12 0
  refine (scanL_nil 12 1 (by row76) a _).trans machine ?_
  rw [lcfg_nil]
  rstep76 13 0
  rw [cfg_zero_nil]
  done76

/-- Success: the merged input `(d, 1)` is copied next, given `e + 6` blanks after the quota start. -/
theorem success_alloc (d e : ℕ) (R : List Bit) :
    Goes (cfg 44 (0 :: (ones 1 ++ 0 :: ones d)) (zeros (e + 6) ++ R)) (candCfgR d 1 (zeros e ++ R)) :=
  fresh_alloc d 1 e R

/-- Failure with `a ≥ 2`: `(a + 2, b) ↦ (a + 1, b + 1)`, given `e + 7` blanks after the new input. -/
theorem next_alloc (a b e : ℕ) (R : List Bit) :
    Goes (lcfg 8 (ones (a + 2)) (ones (b + 1) ++ (zeros (e + 7) ++ R)))
      (candCfgR (a + 1) (b + 1) (zeros e ++ R)) :=
  (next_candidate a b (e + 6) R).trans machine (fresh_alloc (a + 1) (b + 1) e R)

end BBRank.Zaremba76
