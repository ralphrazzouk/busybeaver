import BBRank.OddMultiperfect31.Macros

/-!
# Wrap-around subtraction on the actual 31-state table

The odd-perfect table saturates: a unit that meets an empty budget is dropped. Here `ERASE/0` instead enters `F1`, which fills the whole gap up to the capacity marker, and `F2`, `F3` erase two cells, so an empty budget of capacity `C` becomes `C - 1`. One unit therefore maps the budget `B` to `wstep C B`, and `n` units to `wsub C B n`. All lemmas are stated on the framed budget, with an arbitrary context beyond the marker.
-/

namespace BBRank.OddMultiperfect31
open Turing Multi
open M31 (machine)

/-- Nearest-cell-first budget, a nonempty gap, and the capacity marker. -/
def budget (C B : ℕ) : List Bit := ones B ++ 0 :: (zeros (C - B) ++ [1])

/-- One subtracted unit: a positive budget loses a cell, an empty one wraps to `C - 1`. -/
def wstep (C B : ℕ) : ℕ := if B = 0 then C - 1 else B - 1

/-- `n` subtracted units. -/
def wsub (C : ℕ) : ℕ → ℕ → ℕ
  | B, 0 => B
  | B, n + 1 => wsub C (wstep C B) n

theorem wstep_le (C B : ℕ) (hB : B ≤ C) : wstep C B ≤ C := by
  unfold wstep; split_ifs <;> omega

theorem wsub_le (C : ℕ) : ∀ n B, B ≤ C → wsub C B n ≤ C
  | 0, _, hB => hB
  | n + 1, B, hB => wsub_le C n _ (wstep_le C B hB)

theorem wsub_add (C : ℕ) : ∀ a b B, wsub C B (a + b) = wsub C (wsub C B a) b
  | 0, b, B => by simp [wsub]
  | a + 1, b, B => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact wsub_add C a b (wstep C B)

def subCfg (p C B : ℕ) (L R : List Bit) : Multi.Cfg 31 2 :=
  lcfg 15 (ones p ++ 0 :: (budget C B ++ L)) R

/-- SUB just left of the hole representing the current unit; `p` further units remain to its left. -/
def subHoleCfg (p C B : ℕ) (L R : List Bit) : Multi.Cfg 31 2 :=
  lcfg 16 (ones p ++ 0 :: (budget C B ++ L)) (0 :: R)

theorem budget_cons (C s : ℕ) (L : List Bit) (hs : s + 1 ≤ C) :
    (ones s ++ 0 :: (0 :: (zeros (C - (s + 1)) ++ [1]) ++ L) : List Bit) = budget C s ++ L := by
  unfold budget
  rw [show C - s = C - (s + 1) + 1 by omega]
  simp [zeros, List.replicate_succ]

/-- A positive budget loses its far cell; the hole is restored. -/
theorem sub_hole_positive (p C s : ℕ) (L R : List Bit) (hs : s + 1 ≤ C) :
    Goes (subHoleCfg p C (s + 1) L R) (subCfg p C s L (1 :: R)) := by
  unfold subHoleCfg subCfg budget
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  rw [show C - s = C - (s + 1) + 1 by omega, show zeros (C - (s + 1) + 1) = 0 :: zeros (C - (s + 1)) from rfl]
  simp only [List.cons_append]
  generalize zeros (C - (s + 1)) ++ 1 :: L = Z
  refine (scanL 16 1 (by row31) p _ _).trans machine ?_
  lstep31 17 0
  refine (scanL 17 1 (by row31) (s + 1) _ _).trans machine ?_
  rstep31 18 0
  change Goes (cfg 18 (0 :: Z) (1 :: (ones s ++ 0 :: (ones p ++ 0 :: R)))) _
  rstep31 19 0
  refine (scanR 19 1 (by row31) s _ _).trans machine ?_
  rstep31 20 0
  refine (scanR 20 1 (by row31) p _ _).trans machine ?_
  change Goes (lcfg 20 (0 :: (ones p ++ 0 :: (ones s ++ 0 :: 0 :: Z))) R) _
  lstep31 15 1
  done31

/-- An empty budget wraps: the gap is filled up to the marker and two cells are erased, leaving `C - 1`. -/
theorem sub_hole_wrap (p C : ℕ) (L R : List Bit) (hC : 1 ≤ C) :
    Goes (subHoleCfg p C 0 L R) (subCfg p C (C - 1) L (1 :: R)) := by
  obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
  unfold subHoleCfg subCfg budget
  rw [Nat.sub_zero, show c + 1 - 1 = c by omega, show c + 1 - c = 1 by omega]
  simp only [List.append_assoc, List.cons_append, List.singleton_append, ones, List.replicate_zero, List.nil_append]
  refine (scanL 16 1 (by row31) p _ _).trans machine ?_
  lstep31 17 0
  change Goes (cfg 17 (zeros (c + 1) ++ 1 :: L) (0 :: 0 :: (ones p ++ 0 :: R))) _
  rstep31 18 0
  change Goes (lcfg 18 (0 :: 0 :: (zeros (c + 1) ++ 1 :: L)) (ones p ++ 0 :: R)) _
  lstep31 23 0
  rw [show (0 :: (zeros (c + 1) ++ 1 :: L) : List Bit) = zeros (c + 2) ++ 1 :: L from rfl]
  refine (sweepL 23 0 1 (by row31) (c + 2) _ _).trans machine ?_
  change Goes (cfg 23 L (1 :: (ones (c + 2) ++ 0 :: (ones p ++ 0 :: R)))) _
  rstep31 29 1
  change Goes (cfg 29 (1 :: L) (1 :: 1 :: (ones c ++ 0 :: (ones p ++ 0 :: R)))) _
  rstep31 30 0
  rstep31 19 0
  refine (scanR 19 1 (by row31) c _ _).trans machine ?_
  rstep31 20 0
  refine (scanR 20 1 (by row31) p _ _).trans machine ?_
  change Goes (lcfg 20 (0 :: (ones p ++ 0 :: (ones c ++ 0 :: 0 :: 1 :: L))) R) _
  lstep31 15 1
  done31

theorem sub_hole_unit (p C B : ℕ) (L R : List Bit) (hC : 1 ≤ C) (hB : B ≤ C) :
    Goes (subHoleCfg p C B L R) (subCfg p C (wstep C B) L (1 :: R)) := by
  rcases B with _ | s
  · simpa [wstep] using sub_hole_wrap p C L R hC
  · simpa [wstep] using sub_hole_positive p C s L R hB

theorem sub_unit (p C B : ℕ) (L R : List Bit) (hC : 1 ≤ C) (hB : B ≤ C) :
    Goes (subCfg (p + 1) C B L R) (subCfg p C (wstep C B) L (1 :: R)) := by
  change Goes (lcfg 15 (1 :: (ones p ++ 0 :: (budget C B ++ L))) R) _
  lstep31 16 0
  exact sub_hole_unit p C B L R hC hB

/-- An arbitrary prefix is restored and subtracted from the budget with wrap-around. -/
theorem sub_sweep (C : ℕ) (hC : 1 ≤ C) (L : List Bit) : ∀ p B (R : List Bit), B ≤ C →
    Goes (subCfg p C B L R) (cfg 14 (0 :: (budget C (wsub C B p) ++ L)) (ones p ++ R))
  | 0, B, R, _ => by
    unfold subCfg
    rstep31 14 0
    done31
  | p + 1, B, R, hB => by
    have h := (sub_unit p C B L R hC hB).trans machine (sub_sweep C hC L p (wstep C B) (1 :: R) (wstep_le C B hB))
    simpa [wsub, ones_cons] using h

/-- Unbounded subtraction from the hole entry, counting the hole as one unit. -/
theorem sub_hole_sweep (p C B : ℕ) (L R : List Bit) (hC : 1 ≤ C) (hB : B ≤ C) :
    Goes (subHoleCfg p C B L R) (cfg 14 (0 :: (budget C (wsub C B (p + 1)) ++ L)) (ones (p + 1) ++ R)) := by
  have h := (sub_hole_unit p C B L R hC hB).trans machine (sub_sweep C hC L p (wstep C B) (1 :: R) (wstep_le C B hB))
  simpa [wsub, ones_cons] using h

/-- Restore the split and take NEWMARK/1 on a known source one, advancing the divisor by two. -/
theorem sub_finish (d r : ℕ) (X R : List Bit) :
    Goes (cfg 14 (0 :: X) (ones d ++ 0 :: (ones (r + 1) ++ 0 :: R)))
      (cfg 0 (ones (d + 2) ++ 0 :: X) (ones r ++ 0 :: R)) := by
  refine (scanR 14 1 (by row31) d _ _).trans machine ?_
  rstep31 26 1
  change Goes (cfg 26 (ones (d + 1) ++ 0 :: X) (1 :: (ones r ++ 0 :: R))) _
  rstep31 0 1
  done31

theorem sub_hole_run (p r C B : ℕ) (L R : List Bit) (hC : 1 ≤ C) (hB : B ≤ C) :
    Goes (subHoleCfg p C B L (0 :: (ones (r + 1) ++ 0 :: R)))
      (cfg 0 (ones (p + 3) ++ 0 :: (budget C (wsub C B (p + 1)) ++ L)) (ones r ++ 0 :: R)) :=
  (sub_hole_sweep p C B L _ hC hB).trans machine (sub_finish (p + 1) r _ R)

end BBRank.OddMultiperfect31
