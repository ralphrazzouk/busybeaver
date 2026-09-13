import BBRank.OddPerfect34.Trial

/-! Right-to-left hole COPY, three-cell budget seeding, and the essential g9/1 separator repair. All lengths and untouched contexts are symbolic. -/

namespace BBRank.OddPerfect34
open Turing Multi
open M34 (machine)

theorem copy_visit (p s : ℕ) (L R : List Bit) :
    Goes (lcfg 30 (ones (p + 1) ++ 0 :: (ones s ++ 0 :: L)) R)
      (lcfg 30 (ones p ++ 0 :: (ones (s + 1) ++ L)) (1 :: R)) := by
  change Goes (lcfg 30 (1 :: (ones p ++ 0 :: (ones s ++ 0 :: L))) R) _
  lstep34 31 0
  refine (scanL 31 1 (by row34) p _ _).trans machine ?_
  lstep34 1 0
  refine (scanL 1 1 (by row34) s _ _).trans machine ?_
  rstep34 32 1
  refine (scanR 32 1 (by row34) s _ _).trans machine ?_
  rstep34 33 0
  refine (scanR 33 1 (by row34) p _ _).trans machine ?_
  simp only [ones_cons]
  change Goes (lcfg 33 (0 :: (ones p ++ 0 :: (ones (s + 1) ++ L))) R) _
  lstep34 30 1
  done34

theorem copy_run (p : ℕ) : ∀ s (L R : List Bit),
    Goes (lcfg 30 (ones p ++ 0 :: (ones s ++ (zeros p ++ L))) R)
      (lcfg 30 (0 :: (ones (s + p) ++ L)) (ones p ++ R)) := by
  induction p with
  | zero => intro s L R; simpa using ReachesM.refl machine (lcfg 30 (0 :: (ones s ++ L)) R)
  | succ p ih =>
    intro s L R
    refine (copy_visit p s (zeros p ++ L) R).trans machine ?_
    have h := ih (s + 1) L (1 :: R)
    simpa only [ones_cons, Nat.add_assoc, Nat.add_comm 1 p] using h

/-- Consume one budget cell as the new separator, then enter g2 on the third source one. -/
theorem copy_finish (s n : ℕ) (L R : List Bit) :
    Goes (lcfg 30 (0 :: (ones (s + 1) ++ L)) (ones (n + 2) ++ R))
      (cfg 2 (ones 2 ++ 0 :: (ones s ++ L)) (ones (n + 1) ++ R)) := by
  lstep34 9 1
  change Goes (cfg 9 (ones s ++ L) (1 :: 1 :: (ones (n + 2) ++ R))) _
  rstep34 28 0
  rstep34 29 1
  rstep34 2 1
  done34

/-- Seed three budget cells, append one new rightmost source cell, and return to the last old source cell. -/
theorem seed (n : ℕ) (L R : List Bit) :
    Goes (lcfg 2 (0 :: 0 :: 0 :: 0 :: L) (ones n ++ 0 :: R))
      (lcfg 30 (ones n ++ 0 :: (ones 3 ++ L)) (1 :: R)) := by
  lstep34 28 0
  lstep34 29 1
  lstep34 1 1
  rstep34 32 1
  refine (scanR 32 1 (by row34) 2 _ _).trans machine ?_
  rstep34 33 0
  refine (scanR 33 1 (by row34) n _ _).trans machine ?_
  change Goes (lcfg 33 (0 :: (ones n ++ 0 :: (ones 3 ++ L))) R) _
  lstep34 30 1
  done34

/-- Entire reset after FIND has located the source separator in cleared budget space. -/
theorem reset (n : ℕ) :
    Goes (cfg 2 [0] (0 :: (ones (n + 1) ++ [0]))) (phaseCfg 0 n (n + 3)) := by
  have hseed := seed (n + 1) (zeros (n + 1)) []
  have hcopy := copy_run (n + 1) 3 [] [1]
  have hfinish := copy_finish (n + 3) n [] [0]
  have h1 : Goes (cfg 2 [0] (0 :: (ones (n + 1) ++ [0])))
      (lcfg 30 (ones (n + 1) ++ 0 :: (ones 3 ++ (zeros (n + 1) ++ []))) [1]) := by
    simp only [List.append_nil, lcfg_cons] at hseed ⊢
    convert hseed using 1
    blank34
  have h := h1.trans machine hcopy
  have he : 3 + (n + 1) = (n + 3) + 1 := by omega
  rw [he] at h
  have h2 : Goes (lcfg 30 (0 :: (ones (n + 3 + 1) ++ [])) (ones (n + 1) ++ [1]))
      (phaseCfg 0 n (n + 3)) := by
    have hr : ones (n + 1) ++ [1] = ones (n + 2) := by
      exact (List.replicate_succ' (n + 1) 1).symm
    rw [hr]
    unfold phaseCfg
    simp only [lcfg_cons] at hfinish ⊢
    convert hfinish using 1 <;> blank34
  exact h.trans machine h2

end BBRank.OddPerfect34
