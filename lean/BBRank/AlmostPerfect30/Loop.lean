import BBRank.AlmostPerfect30.Trial

/-! Odd-divisor progression on an even physical span; the capacity marker is preserved even through saturated subtraction. -/

namespace BBRank.AlmostPerfect30
open Turing Multi
open M30 (machine)

/-- Divisor 2k+1, physical span 2(k+r+1), and a separately recorded capacity C. -/
def phaseCfg (C k r B : ℕ) : Multi.Cfg 30 2 :=
  cfg 0 (ones (2 * k + 1) ++ 0 :: budget C B) (ones (2 * r + 1) ++ [0])

def judgeCfg (C M B : ℕ) : Multi.Cfg 30 2 := lcfg 22 (budget C B) (0 :: (ones M ++ [0]))
abbrev finalCfg (M B : ℕ) := judgeCfg M M B

/-- All proper odd divisors to test, starting at 2k+1; the self-divisor is not included. -/
def cost (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, r + 1 => (if 2 * k + 1 ∣ n then 2 * k + 1 else 0) + cost n (k + 1) r

theorem phase_step (C k r B : ℕ) (hB : B ≤ C) :
    Goes (phaseCfg C k (r + 1) B)
      (phaseCfg C (k + 1) r (if 2 * k + 1 ∣ 2 * (k + r + 1) + 1 then B - (2 * k + 1) else B)) := by
  have h := trial_step C (2 * k) (2 * r + 1) B hB
  have h1 : 2 * (r + 1) + 1 = 2 * r + 1 + 2 := by omega
  have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have h3 : 2 * (k + r + 1) + 1 = 2 * k + (2 * r + 1) + 2 := by omega
  simpa only [phaseCfg, h1, h2, h3] using h

theorem phase_end (C k B : ℕ) : Goes (phaseCfg C k 0 B) (judgeCfg C (2 * (k + 1)) B) := by
  unfold phaseCfg judgeCfg
  rstep30 1 1
  change Goes (lcfg 1 (0 :: (ones (2 * k + 2) ++ 0 :: budget C B)) []) _
  lstep30 21 0
  refine (scanL 21 1 (by row30) (2 * k + 2) _ _).trans machine ?_
  lstep30 22 0
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  done30

theorem phase_loop (r : ℕ) : ∀ C k B, B ≤ C →
    Goes (phaseCfg C k r B)
      (judgeCfg C (2 * (k + r + 1)) (B - cost (2 * (k + r) + 1) k r)) := by
  induction r with
  | zero => intro C k B _; simpa [cost] using phase_end C k B
  | succ r ih =>
    intro C k B hB
    refine (phase_step C k r B hB).trans machine ?_
    have hb : (if 2 * k + 1 ∣ 2 * (k + r + 1) + 1 then B - (2 * k + 1) else B) ≤ C := by
      split_ifs <;> omega
    have h := ih C (k + 1) _ hb
    have he : k + 1 + r = k + r + 1 := by omega
    rw [he] at h
    by_cases hd : 2 * k + 1 ∣ 2 * (k + (r + 1)) + 1 <;>
      simpa [cost, hd, Nat.add_assoc, Nat.sub_sub] using h

theorem round_to_final (r B : ℕ) (hB : B ≤ 2 * (r + 1)) :
    Goes (phaseCfg (2 * (r + 1)) 0 r B)
      (finalCfg (2 * (r + 1)) (B - cost (2 * r + 1) 0 r)) := by
  simpa only [Nat.zero_add] using phase_loop r (2 * (r + 1)) 0 B hB

end BBRank.AlmostPerfect30
