import BBRank.GoldbachOther42.Step

/-! Exhaustion: when the travelling hole finds a one-cell candidate block, `p - 2k` would be negative, so the current `n` has no representation. The failure is counted in a unary block two cells left of the candidate; after two earlier failures the third one halts. -/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

theorem lcfg_zeros (q : State) (L X : List Bit) (z : ℕ) : lcfg q L (X ++ zeros z) = lcfg q L X := by
  unfold lcfg
  simp [mk_zeros]

/-- Partial processing: `r` cells of `k` while the block shrinks by `2r`, leaving `s` cells. -/
theorem hole_steps_part (c m s : ℕ) (R : List Bit) : ∀ r p j,
    Goes (holeCfg c (p + 2 * r) m j (r + s) R) (holeCfg c p (m + 2 * r) (j + r) s R)
  | 0, p, j => by simpa using ReachesM.refl machine (holeCfg c p m j s R)
  | r + 1, p, j => by
    have h1 := hole_step c (p + 2 * r) m j (r + s) R
    rw [show p + 2 * r + 2 = p + 2 * (r + 1) by omega, show r + s + 1 = r + 1 + s by omega] at h1
    refine h1.trans machine ?_
    have h2 := hole_steps_part c (m + 2) s R r p (j + 1)
    rw [show m + 2 * (r + 1) = m + 2 + 2 * r by omega, show j + (r + 1) = j + 1 + r by omega]
    exact h2

/-- From RET on the counter separator: re-enter the prime path, which fills both separators and resets `k`, giving the clean entry for `n + 2` with the new count `c`. -/
theorem after_count (c m j r : ℕ) :
    Goes (cfg RET (ones c) (0 :: 1 :: 0 :: (ones m ++ 0 :: (ones j ++ 0 :: (ones r ++ zeros 4)))))
      (testCfg c (m + 3) 0 1) := by
  rstepGo R1 0
  rstepGo R1 1
  rstepGo R2 1
  refine (scanR R2 1 (by rowGo) m _ _).trans machine ?_
  rstepGo R3 1
  obtain ⟨z, hz⟩ := reset_tail j r (1 :: (ones m ++ 1 :: 1 :: 0 :: ones c)) []
  rw [show (ones r ++ zeros 4 : List Bit) = ones r ++ (zeros 4 ++ []) by simp]
  refine hz.trans machine ?_
  have hl : (0 :: 0 :: 1 :: (ones m ++ 1 :: 1 :: 0 :: ones c) : List Bit) =
      ones 0 ++ 0 :: (ones 0 ++ 0 :: (ones (m + 3) ++ 0 :: ones c)) := by
    simp only [ones_cons]
    rfl
  rw [hl]
  refine (walk_run 0 0 (m + 3) (ones c) _).trans machine ?_
  unfold testCfg
  rw [show (ones (m + 3) ++ 0 :: (ones 0 ++ 0 :: (ones 0 ++ 1 :: (zeros z ++ []))) : List Bit) =
      (ones (m + 3) ++ 0 :: (ones 0 ++ 0 :: ones 1)) ++ zeros z by simp [ones], cfg_zeros]
  doneGo

/-- The candidate block is down to one cell: walk to the counter. -/
theorem to_counter (c m j r : ℕ) (R : List Bit) :
    Goes (holeCfg c 1 m j r R)
      (lcfg K1 (ones c) (0 :: 1 :: 0 :: (ones m ++ 0 :: (ones j ++ 0 :: (ones r ++ R))))) := by
  unfold holeCfg
  refine (scanL P1 1 (by rowGo) j _ _).trans machine ?_
  lstepGo P2 0
  refine (scanL P2 1 (by rowGo) m _ _).trans machine ?_
  lstepGo Q4 0
  change Goes (lcfg Q4 (1 :: 0 :: ones c) _) _
  lstepGo S2 1
  lstepGo K1 0
  doneGo

/-- First failure: the counter becomes one cell. -/
theorem exhaust_zero (m j r : ℕ) :
    Goes (holeCfg 0 1 m j r []) (testCfg 1 (m + 3) 0 1) := by
  rw [show holeCfg 0 1 m j r [] = holeCfg 0 1 m j r (zeros 4) by
    unfold holeCfg; rw [show (0 :: (ones r ++ zeros 4) : List Bit) = (0 :: (ones r ++ [])) ++ zeros 4 by simp,
      lcfg_zeros]]
  refine (to_counter 0 m j r _).trans machine ?_
  change Goes (cfg K1 [] (0 :: 0 :: 1 :: 0 :: (ones m ++ 0 :: (ones j ++ 0 :: (ones r ++ zeros 4))))) _
  rstepGo RET 1
  exact after_count 1 m j r

/-- Second failure: the counter becomes two cells. -/
theorem exhaust_one (m j r : ℕ) :
    Goes (holeCfg 1 1 m j r []) (testCfg 2 (m + 3) 0 1) := by
  rw [show holeCfg 1 1 m j r [] = holeCfg 1 1 m j r (zeros 4) by
    unfold holeCfg; rw [show (0 :: (ones r ++ zeros 4) : List Bit) = (0 :: (ones r ++ [])) ++ zeros 4 by simp,
      lcfg_zeros]]
  refine (to_counter 1 m j r _).trans machine ?_
  change Goes (lcfg K1 [1] _) _
  lstepGo K2 1
  change Goes (cfg K2 [] (0 :: 1 :: 0 :: 1 :: 0 :: (ones m ++ 0 :: (ones j ++ 0 :: (ones r ++ zeros 4))))) _
  rstepGo RET 1
  rstepGo RET 1
  exact after_count 2 m j r

/-- Third failure: K2 reads the second counter cell and the machine halts. -/
theorem exhaust_two (m j r : ℕ) :
    ∃ C, Goes (holeCfg 2 1 m j r []) C ∧ Multi.step machine C = none := by
  refine ⟨lcfg K2 [1] (1 :: 0 :: 1 :: 0 :: (ones m ++ 0 :: (ones j ++ 0 :: (ones r ++ [])))), ?_, ?_⟩
  · refine (to_counter 2 m j r _).trans machine ?_
    change Goes (lcfg K1 [1, 1] _) _
    lstepGo K2 1
    doneGo
  · simp [Multi.step, lcfg, machine_rows, rows]

end BBRank.GoldbachOther42
