import BBRank.OddMultiperfect31.Trial

/-! Odd-divisor progression on an even physical span; the capacity marker is preserved through wrap-around subtraction. -/

namespace BBRank.OddMultiperfect31
open Turing Multi
open M31 (machine)

/-- Divisor 2k+1, physical span 2(k+r+1), and a separately recorded capacity C. -/
def phaseCfg (C k r B : ℕ) : Multi.Cfg 31 2 :=
  cfg 0 (ones (2 * k + 1) ++ 0 :: budget C B) (ones (2 * r + 1) ++ [0])

def judgeCfg (C M B : ℕ) : Multi.Cfg 31 2 := lcfg 22 (budget C B) (0 :: (ones M ++ [0]))

/-- All proper odd divisors to test, starting at 2k+1; the self-divisor is not included. -/
def cost (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, r + 1 => (if 2 * k + 1 ∣ n then 2 * k + 1 else 0) + cost n (k + 1) r

theorem phase_step (C k r B : ℕ) (hC : 1 ≤ C) (hB : B ≤ C) :
    Goes (phaseCfg C k (r + 1) B)
      (phaseCfg C (k + 1) r (if 2 * k + 1 ∣ 2 * (k + r + 1) + 1 then wsub C B (2 * k + 1) else B)) := by
  have h := trial_step C (2 * k) (2 * r + 1) B hC hB
  have h1 : 2 * (r + 1) + 1 = 2 * r + 1 + 2 := by omega
  have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have h3 : 2 * (k + r + 1) + 1 = 2 * k + (2 * r + 1) + 2 := by omega
  simpa only [phaseCfg, h1, h2, h3] using h

theorem phase_end (C k B : ℕ) : Goes (phaseCfg C k 0 B) (judgeCfg C (2 * (k + 1)) B) := by
  unfold phaseCfg judgeCfg
  rstep31 1 1
  change Goes (lcfg 1 (0 :: (ones (2 * k + 2) ++ 0 :: budget C B)) []) _
  lstep31 21 0
  refine (scanL 21 1 (by row31) (2 * k + 2) _ _).trans machine ?_
  lstep31 22 0
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  done31

theorem phase_loop (C : ℕ) (hC : 1 ≤ C) (r : ℕ) : ∀ k B, B ≤ C →
    Goes (phaseCfg C k r B)
      (judgeCfg C (2 * (k + r + 1)) (wsub C B (cost (2 * (k + r) + 1) k r))) := by
  induction r with
  | zero => intro k B _; simpa [cost, wsub] using phase_end C k B
  | succ r ih =>
    intro k B hB
    refine (phase_step C k r B hC hB).trans machine ?_
    have hb : (if 2 * k + 1 ∣ 2 * (k + r + 1) + 1 then wsub C B (2 * k + 1) else B) ≤ C := by
      split_ifs
      · exact wsub_le C _ B hB
      · exact hB
    have h := ih (k + 1) _ hb
    have he : k + 1 + r = k + r + 1 := by omega
    rw [he] at h
    have hn : 2 * (k + (r + 1)) + 1 = 2 * (k + r + 1) + 1 := by omega
    by_cases hd : 2 * k + 1 ∣ 2 * (k + r + 1) + 1
    · rw [if_pos hd, ← wsub_add] at h
      simpa [cost, hn, hd, show k + (r + 1) + 1 = k + r + 1 + 1 by omega] using h
    · rw [if_neg hd] at h
      simpa [cost, hn, hd, show k + (r + 1) + 1 = k + r + 1 + 1 by omega] using h

theorem round_to_final (r : ℕ) (C : ℕ) (hC : 1 ≤ C) :
    Goes (phaseCfg C 0 r C) (judgeCfg C (2 * (r + 1)) (wsub C C (cost (2 * r + 1) 0 r))) := by
  simpa only [Nat.zero_add] using phase_loop C hC r 0 C le_rfl

end BBRank.OddMultiperfect31
