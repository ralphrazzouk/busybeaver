import BBRank.OddPerfect34.Trial

/-! Composition of the fixed-span divisor phases into the complete descending-suffix loop. -/

namespace BBRank.OddPerfect34
open Turing Multi
open M34 (machine)

def finalCfg (n s : ℕ) : Multi.Cfg 34 2 :=
  lcfg 24 (ones s ++ [0]) (0 :: (ones n ++ [0]))

/-- Sum of the next `r` trial divisors, beginning at `d+2`. -/
def cost (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, r + 1 => (if d + 2 ∣ n then d + 2 else 0) + cost n (d + 1) r

/-- Exhaustion is g3/0; the reassigned g2/0 is never used at a proper phase entry. -/
theorem phase_end (d s : ℕ) : Goes (phaseCfg d 0 s) (finalCfg (d + 3) s) := by
  unfold phaseCfg finalCfg
  rstep34 3 1
  change Goes (lcfg 3 (0 :: (ones (d + 3) ++ 0 :: (ones s ++ [0]))) []) _
  lstep34 23 0
  refine (scanL 23 1 (by row34) (d + 3) _ _).trans machine ?_
  lstep34 24 0
  done34

/-- The complete source-preserving divisor loop computes the stated saturated budget. -/
theorem phase_loop (r : ℕ) : ∀ d s,
    Goes (phaseCfg d r s) (finalCfg (d + r + 3) (s - cost (d + r + 3) d r)) := by
  induction r with
  | zero => intro d s; simpa [cost] using phase_end d s
  | succ r ih =>
    intro d s
    have he : d + 1 + r + 3 = d + (r + 1) + 3 := by omega
    refine (trial_step d r s).trans machine ?_
    have h := ih (d + 1) (if d + 2 ∣ d + r + 4 then s - (d + 2) else s)
    rw [he] at h
    by_cases hd : d + 2 ∣ d + (r + 4) <;>
      simpa [cost, hd, Nat.add_assoc, Nat.sub_sub] using h

theorem round_to_final (r s : ℕ) :
    Goes (phaseCfg 0 r s) (finalCfg (r + 3) (s - cost (r + 3) 0 r)) := by
  simpa only [Nat.zero_add] using phase_loop r 0 s

end BBRank.OddPerfect34
