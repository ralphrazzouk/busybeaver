import BBRank.Markov65.Macros

/-! Literal blank startup, including the promoted BOOT5 shortcut. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

@[simp] theorem blank_replicate (z : ℕ) :
    ListBlank.mk (List.replicate z (0 : Bit)) = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨z, rfl⟩)

macro "rboot65" q:num w:num : tactic =>
  `(tactic| (apply Runs.trans (t := 1); · apply runR (q' := $q) (w := $w); row65))
macro "lboot65" q:num w:num : tactic =>
  `(tactic| (apply Runs.trans (t := 1); · apply runL (q' := $q) (w := $w); row65))

/-- The six-step boot footprint, with arbitrary surrounding tape. -/
theorem boot_footprint (L R : List Bit) :
    Runs 6 (cfg 0 L (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: R))
      (cfg 49 (0 :: 0 :: 1 :: 1 :: L) (0 :: 1 :: R)) := by
  rboot65 53 1
  rboot65 1 1
  rboot65 15 0
  rboot65 23 0
  rboot65 22 0
  change Runs 1 (lcfg 22 (0 :: 0 :: 0 :: 0 :: 1 :: 1 :: L) R) _
  exact runL _ _ (by row65)

/-- Genuine infinite blank tape, not a finite observer configuration. -/
theorem blank_init : Multi.init (k := 2) (by decide : 0 < 65) = cfg 0 [] (zeros 6) := by
  unfold Multi.init cfg Tape.mk₁ Tape.mk₂ Tape.mk'
  change (⟨0, ⟨0, ListBlank.mk [], ListBlank.mk []⟩⟩ : Multi.Cfg 65 2) =
    ⟨0, ⟨0, ListBlank.mk [], ListBlank.mk (zeros 5)⟩⟩
  rw [blank_replicate]

def bootCfg : Multi.Cfg 65 2 := cfg 49 [0, 0, 1, 1] [0, 1]

theorem boot_steps : Runs 6 (Multi.init (by decide : 0 < 65)) bootCfg := by
  rw [blank_init]
  exact boot_footprint [] []

theorem boot_reaches : Goes (Multi.init (by decide : 0 < 65)) bootCfg := boot_steps.goes

/-- REFILL writes an arbitrary zero span and stops at the capacity marker. Its final head is the last newly filled cell. -/
theorem refill_span (n : ℕ) (L R : List Bit) :
    Goes (cfg 49 L (zeros n ++ 1 :: R)) (lcfg 26 (ones n ++ L) (1 :: R)) := by
  refine (sweepR 49 0 1 (by row65) n L _).trans machine ?_
  change Goes (lcfg 49 (1 :: (ones n ++ L)) R) _
  lstep65 26 1
  done65

end BBRank.Markov65
