import BBRank.GoldbachOther42.Route

/-! One search step on the canonical tape `1^c 0 1^p 0 1^m 0 1^k`: a prime `p` moves on to the next candidate, a composite `p` moves the `p|m` separator left by `2k` with a travelling hole through `k`, and running out of `p` counts a failure (and halts on the third). -/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

/-- The gadget's entry on the candidate block `p`, with the failure counter `c`, the square part `m` and the odd step `k`. -/
def testCfg (c p m k : ℕ) : Multi.Cfg 42 2 :=
  cfg G0 (0 :: ones c) (ones p ++ 0 :: (ones m ++ 0 :: ones k))

/-- The travelling hole: `j` cells of `k` processed, the hole, `r` cells left, then the tail `R`. -/
def holeCfg (c p m j r : ℕ) (R : List Bit) : Multi.Cfg 42 2 :=
  lcfg P1 (ones j ++ 0 :: (ones m ++ 0 :: (ones p ++ 0 :: ones c))) (0 :: (ones r ++ R))

theorem lcfg_zeros_left (q : State) (a : Bit) (L X : List Bit) (z : ℕ) :
    lcfg q (a :: (L ++ zeros z)) X = lcfg q (a :: L) X := by
  unfold lcfg
  simp [mk_zeros]

theorem ones_two (p : ℕ) (L : List Bit) : ones (p + 2) ++ L = 1 :: 1 :: (ones p ++ L) := by
  simp [ones, List.replicate_succ, replicate_cons]

/-- A prime candidate: both separators are filled, `k` becomes one cell, and the machine enters the next candidate `p + m + 2` with `a = 0`. -/
theorem prime_next (c p m k : ℕ) (hp : Nat.Prime p) :
    Goes (testCfg c p m k) (testCfg c (p + m + 2) 0 1) := by
  unfold testCfg
  refine (prime_run p (ones c) (ones m ++ 0 :: ones k) hp).trans machine ?_
  unfold primeCfg
  refine (scanR R2 1 (by rowGo) m _ _).trans machine ?_
  rstepGo R3 1
  rw [← cfg_zeros _ _ (ones k) 5]
  obtain ⟨z, hz⟩ := reset_tail k 0 (1 :: (ones m ++ 1 :: (ones p ++ 0 :: ones c))) []
  have hk : (ones k ++ zeros 5 : List Bit) = ones k ++ 0 :: (ones 0 ++ (zeros 4 ++ [])) := rfl
  rw [hk]
  refine hz.trans machine ?_
  have hl : (0 :: 0 :: 1 :: (ones m ++ 1 :: (ones p ++ 0 :: ones c)) : List Bit) =
      ones 0 ++ 0 :: (ones 0 ++ 0 :: (ones (p + m + 2) ++ 0 :: ones c)) := by
    simp only [ones_cons, ones_append]
    rw [show p + m + 2 = (m + 1 + p) + 1 by omega]
    rfl
  rw [hl]
  refine (walk_run 0 0 (p + m + 2) (ones c) _).trans machine ?_
  rw [show (ones 0 ++ 1 :: (zeros z ++ []) : List Bit) = ones 1 ++ zeros z by simp [ones]]
  rw [show (ones (p + m + 2) ++ 0 :: (ones 0 ++ 0 :: (ones 1 ++ zeros z)) : List Bit) =
      (ones (p + m + 2) ++ 0 :: (ones 0 ++ 0 :: ones 1)) ++ zeros z by simp]
  rw [cfg_zeros]
  doneGo

/-- A composite candidate opens the travelling hole at `k`'s first cell. -/
theorem comp_start (c p m k : ℕ) (hp1 : 1 ≤ p) (hnp : ¬ Nat.Prime p) :
    Goes (testCfg c p m (k + 1)) (holeCfg c p m 0 k []) := by
  unfold testCfg holeCfg
  refine (composite_run p (ones c) (ones m ++ 0 :: ones (k + 1)) hp1 hnp).trans machine ?_
  unfold compCfg
  refine (scanR C2 1 (by rowGo) m _ _).trans machine ?_
  rstepGo S4 0
  change Goes (lcfg S4 (1 :: 0 :: (ones m ++ 0 :: (ones p ++ 0 :: ones c))) (ones k)) _
  lstepGo P1 0
  rw [List.append_nil]
  doneGo

/-- One processed cell of `k`: the `p|m` separator moves two cells left and the hole advances. -/
theorem hole_step (c p m j r : ℕ) (R : List Bit) :
    Goes (holeCfg c (p + 2) m j (r + 1) R) (holeCfg c p (m + 2) (j + 1) r R) := by
  unfold holeCfg
  refine (scanL P1 1 (by rowGo) j _ _).trans machine ?_
  lstepGo P2 0
  refine (scanL P2 1 (by rowGo) m _ _).trans machine ?_
  lstepGo Q4 0
  rw [ones_two]
  lstepGo S2 1
  change Goes (cfg S2 (ones p ++ 0 :: ones c) (1 :: 1 :: 0 :: (ones m ++ 0 :: (ones j ++ 0 :: (ones (r + 1) ++ R))))) _
  rstepGo G9 0
  rstepGo S4 1
  rstepGo Q1 1
  refine (scanR Q1 1 (by rowGo) m _ _).trans machine ?_
  rstepGo Q2 0
  refine (scanR Q2 1 (by rowGo) j _ _).trans machine ?_
  rstepGo Q3 1
  change Goes (lcfg Q3 (1 :: 1 :: (ones j ++ 0 :: (ones m ++ 1 :: 1 :: 0 :: (ones p ++ 0 :: ones c))))
    (ones r ++ R)) _
  lstepGo P1 0
  have hj : (1 :: (ones j ++ 0 :: (ones m ++ 1 :: 1 :: 0 :: (ones p ++ 0 :: ones c))) : List Bit) =
      ones (j + 1) ++ 0 :: (ones (m + 2) ++ 0 :: (ones p ++ 0 :: ones c)) := by
    simp only [ones_cons]
    rfl
  rw [hj]
  doneGo

/-- All remaining cells of `k` processed while the candidate block stays at least two cells long. -/
theorem hole_steps (c m R) : ∀ r p j, Goes (holeCfg c (p + 2 * r) m j r R) (holeCfg c p (m + 2 * r) (j + r) 0 R)
  | 0, p, j => by simpa using ReachesM.refl machine (holeCfg c p m j 0 R)
  | r + 1, p, j => by
    have h1 := hole_step c (p + 2 * r) m j r R
    rw [show p + 2 * r + 2 = p + 2 * (r + 1) by omega] at h1
    have h2 := hole_steps c (m + 2) R r p (j + 1)
    refine h1.trans machine ?_
    rw [show m + 2 * (r + 1) = m + 2 + 2 * r by omega, show j + (r + 1) = j + 1 + r by omega]
    exact h2

/-- The last cell of `k`: the separator moves, and `k` grows by two cells before the walk back. -/
theorem hole_last (c p m j : ℕ) :
    Goes (holeCfg c (p + 2) m j 0 []) (testCfg c p (m + 2) (j + 3)) := by
  unfold holeCfg testCfg
  rw [show (ones 0 ++ ([] : List Bit)) = [] from rfl]
  refine (scanL P1 1 (by rowGo) j _ _).trans machine ?_
  lstepGo P2 0
  refine (scanL P2 1 (by rowGo) m _ _).trans machine ?_
  lstepGo Q4 0
  rw [ones_two]
  lstepGo S2 1
  change Goes (cfg S2 (ones p ++ 0 :: ones c) (1 :: 1 :: 0 :: (ones m ++ 0 :: (ones j ++ [0])))) _
  rstepGo G9 0
  rstepGo S4 1
  rstepGo Q1 1
  refine (scanR Q1 1 (by rowGo) m _ _).trans machine ?_
  rstepGo Q2 0
  refine (scanR Q2 1 (by rowGo) j _ _).trans machine ?_
  rw [← cfg_zeros _ _ [0] 2]
  change Goes (cfg Q2 (ones j ++ 0 :: (ones m ++ 1 :: 1 :: 0 :: (ones p ++ 0 :: ones c))) (0 :: 0 :: 0 :: [])) _
  rstepGo Q3 1
  rstepGo Q4 1
  change Goes (lcfg Q4 (0 :: 1 :: 1 :: (ones j ++ 0 :: (ones m ++ 1 :: 1 :: 0 :: (ones p ++ 0 :: ones c)))) []) _
  lstepGo W1 1
  have hl : (1 :: 1 :: (ones j ++ 0 :: (ones m ++ 1 :: 1 :: 0 :: (ones p ++ 0 :: ones c))) : List Bit) =
      ones (j + 2) ++ 0 :: (ones (m + 2) ++ 0 :: (ones p ++ 0 :: ones c)) := by
    simp only [ones_cons]
    rfl
  rw [hl]
  refine (walk_run (j + 2) (m + 2) p (ones c) _).trans machine ?_
  rw [show (ones (j + 2) ++ [1] : List Bit) = ones (j + 3) from (List.replicate_succ' _ _).symm]
  doneGo

/-- A composite candidate with room for the whole step: `a` advances, `p -= 2k`, `m += 2k`, `k += 2`. -/
theorem comp_next (c p m k : ℕ) (hnp : ¬ Nat.Prime (p + 2 * k + 2)) :
    Goes (testCfg c (p + 2 * k + 2) m (k + 1)) (testCfg c p (m + 2 * k + 2) (k + 3)) := by
  refine (comp_start c _ m k (by omega) hnp).trans machine ?_
  have h := hole_steps c m [] k (p + 2) 0
  rw [show p + 2 + 2 * k = p + 2 * k + 2 by omega, Nat.zero_add] at h
  refine h.trans machine ?_
  have h' := hole_last c p (m + 2 * k) k
  rwa [show m + 2 * k + 2 = m + 2 * k + 2 from rfl] at h'

end BBRank.GoldbachOther42
