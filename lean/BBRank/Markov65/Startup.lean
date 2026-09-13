import BBRank.Markov65.Capacity

/-! From the literal blank boot to the actual first A_CHECK candidate, using symbolic refill, capacity extension, and positive-T growth rather than a sampled execution. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)

@[simp] theorem blank_append (l : List Bit) (n : ℕ) :
    ListBlank.mk (l ++ zeros n) = ListBlank.mk l :=
  Quotient.sound' (Or.inr ⟨n, rfl⟩)

theorem cfg_pad (q : State) (L R : List Bit) (l r : ℕ) :
    cfg q (L ++ zeros l) (R ++ zeros r) = cfg q L R := by
  unfold cfg Tape.mk₂
  rw [blank_append, blank_append]

/-- A_CHECK at A's first cell. This is the clean geometry, with g+1 blank cells before capacity and a genuine infinite blank tail. -/
def candidateCfg (z q a g : ℕ) (h : Bit) : Multi.Cfg 65 2 :=
  cfg 26 (0 :: (ones q ++ 0 :: (ones z ++ [0]))) (ones a ++ 0 :: (zeros g ++ [1, h]))

/-- The very first candidate has z=2, Q=4, A=0, capacity at position 9, and h=0. -/
theorem startup_candidate : Goes (Multi.init (by decide : 0 < 65)) (candidateCfg 2 4 0 0 0) := by
  refine boot_reaches.trans machine ?_
  have hb : bootCfg = cfg 49 (0 :: 0 :: (ones 2 ++ [0]))
      (zeros 1 ++ 1 :: 0 :: (zeros 4 ++ [])) := by
    exact (cfg_pad 49 [0, 0, 1, 1] [0, 1] 1 5).symm
  rw [hb]
  refine (reconstruct 1 0 0 [] []).trans machine ?_
  exact growth_success 1 0 0 [] [1, 0]

end BBRank.Markov65
