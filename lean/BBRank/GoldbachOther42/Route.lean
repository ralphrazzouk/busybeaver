import BBRank.GoldbachOther42.Prime

/-! Routing lemmas for the 42-state table: the reset tail that rewrites `k` as one cell while tolerating a travelling hole, and the walk back to the candidate block. Every lemma holds for arbitrary block lengths and contexts. -/

namespace BBRank.GoldbachOther42

open Turing Multi
open M42 (machine)

theorem mk_zeros (X : List Bit) (z : ℕ) : ListBlank.mk (X ++ zeros z) = ListBlank.mk X :=
  Quotient.sound' (Or.inr ⟨z, rfl⟩)

/-- Explicit blank cells at the right end of the tape do not change the configuration. -/
theorem cfg_zeros (q : State) (L X : List Bit) (z : ℕ) : cfg q L (X ++ zeros z) = cfg q L X := by
  unfold cfg Tape.mk₂ Tape.mk'
  cases X with
  | nil =>
    cases z with
    | zero => rfl
    | succ z => simp [zeros, List.replicate_succ, ListBlank.head_mk, ListBlank.tail_mk, mk_zeros]
  | cons a X => simp [ListBlank.head_mk, ListBlank.tail_mk, mk_zeros]

/-- Explicit blank cells at the left end of the tape do not change the configuration. -/
theorem cfg_zeros_left (q : State) (L X : List Bit) (z : ℕ) : cfg q (L ++ zeros z) X = cfg q L X := by
  unfold cfg Tape.mk₂ Tape.mk'
  simp [mk_zeros]

/-- R6 erases the rest of `k` up to the hole, R7 erases the cells after the hole, and B1 walks back to the single cell written by R5. -/
theorem erase_run (x y : ℕ) (L R : List Bit) :
    Goes (cfg R6 (1 :: L) (ones x ++ 0 :: (ones y ++ 0 :: R)))
      (lcfg W1 L (1 :: (zeros (x + y + 2) ++ R))) := by
  refine (sweepR R6 1 0 (by rowGo) x _ _).trans machine ?_
  rstepGo R7 0
  refine (sweepR R7 1 0 (by rowGo) y _ _).trans machine ?_
  change Goes (lcfg R7 (0 :: (List.replicate y 0 ++ 0 :: (List.replicate x 0 ++ 1 :: L))) R) _
  lstepGo B1 0
  rw [zeros_cons, ← List.append_assoc,
    show zeros (y + 1) ++ List.replicate x (0 : Bit) = zeros (y + 1 + x) from (List.replicate_add _ _ _).symm]
  refine (sweepL B1 0 0 (by rowGo) (y + 1 + x) _ _).trans machine ?_
  lstepGo W1 1
  rw [zeros_cons, show y + 1 + x + 1 = x + y + 2 by omega]
  doneGo

/-- The reset tail on `k`'s region `1^a 0 1^b`, the `0` being either a travelling hole or the first blank after `k`: R3–R5 write `0 0 1`, and everything after is erased. Four explicit blank cells cover the short cases. -/
theorem reset_tail (a b : ℕ) (L R : List Bit) :
    ∃ z, Goes (cfg R3 L (ones a ++ 0 :: (ones b ++ (zeros 4 ++ R))))
      (lcfg W1 (0 :: 0 :: L) (1 :: (zeros z ++ R))) := by
  rcases a with _ | _ | _ | a
  · -- the hole is k's first cell
    rcases b with _ | _ | b
    · refine ⟨2, ?_⟩
      change Goes (cfg R3 L (0 :: 0 :: 0 :: 0 :: 0 :: R)) _
      rstepGo R4 0
      rstepGo R5 0
      rstepGo R6 1
      exact erase_run 0 0 (0 :: 0 :: L) R
    · refine ⟨3, ?_⟩
      change Goes (cfg R3 L (0 :: 1 :: 0 :: 0 :: 0 :: 0 :: R)) _
      rstepGo R4 0
      rstepGo R5 0
      rstepGo R6 1
      simpa [zeros_cons] using erase_run 0 0 (0 :: 0 :: L) (0 :: R)
    · refine ⟨b + 4, ?_⟩
      change Goes (cfg R3 L (0 :: 1 :: 1 :: (ones b ++ 0 :: 0 :: 0 :: 0 :: R))) _
      rstepGo R4 0
      rstepGo R5 0
      rstepGo R6 1
      simpa [zeros_cons] using erase_run b 0 (0 :: 0 :: L) (0 :: 0 :: R)
  · rcases b with _ | b
    · refine ⟨3, ?_⟩
      change Goes (cfg R3 L (1 :: 0 :: 0 :: 0 :: 0 :: 0 :: R)) _
      rstepGo R4 0
      rstepGo R5 0
      rstepGo R6 1
      simpa [zeros_cons] using erase_run 0 0 (0 :: 0 :: L) (0 :: R)
    · refine ⟨b + 4, ?_⟩
      change Goes (cfg R3 L (1 :: 0 :: 1 :: (ones b ++ 0 :: 0 :: 0 :: 0 :: R))) _
      rstepGo R4 0
      rstepGo R5 0
      rstepGo R6 1
      simpa [zeros_cons] using erase_run b 0 (0 :: 0 :: L) (0 :: 0 :: R)
  · refine ⟨b + 4, ?_⟩
    change Goes (cfg R3 L (1 :: 1 :: 0 :: (ones b ++ 0 :: 0 :: 0 :: 0 :: R))) _
    rstepGo R4 0
    rstepGo R5 0
    rstepGo R6 1
    simpa [zeros_cons] using erase_run b 0 (0 :: 0 :: L) (0 :: 0 :: R)
  · refine ⟨a + b + 5, ?_⟩
    change Goes (cfg R3 L (1 :: 1 :: 1 :: (ones a ++ 0 :: (ones b ++ 0 :: 0 :: 0 :: 0 :: R)))) _
    rstepGo R4 0
    rstepGo R5 0
    rstepGo R6 1
    simpa [zeros_cons] using erase_run a b (0 :: 0 :: L) (0 :: 0 :: 0 :: R)

/-- W1–W3 walk left over `k`, `m` and `p` and enter the gadget on `p`'s first cell. -/
theorem walk_run (k m p : ℕ) (L X : List Bit) :
    Goes (lcfg W1 (ones k ++ 0 :: (ones m ++ 0 :: (ones p ++ 0 :: L))) X)
      (cfg G0 (0 :: L) (ones p ++ 0 :: (ones m ++ 0 :: (ones k ++ X)))) := by
  refine (scanL W1 1 (by rowGo) k _ _).trans machine ?_
  lstepGo W2 0
  refine (scanL W2 1 (by rowGo) m _ _).trans machine ?_
  lstepGo W3 0
  refine (scanL W3 1 (by rowGo) p _ _).trans machine ?_
  change Goes (cfg W3 L (0 :: (ones p ++ 0 :: (ones m ++ 0 :: (ones k ++ X))))) _
  rstepGo G0 0
  doneGo

end BBRank.GoldbachOther42
