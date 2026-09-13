import BBRank.OddPerfect43.Final

/-! Composition of the proved machine macros into complete search rounds. -/

namespace BBRank.OddPerfect43

open Turing Multi
open M43 (machine)

/-- COUNT at the first source cell; the current modulus is `d + 1`. -/
def testCfg (n d s : ℕ) : Multi.Cfg 43 2 := countCfg 0 n 0 d (ones s) []

def judgeCfg (n s : ℕ) : Multi.Cfg 43 2 :=
  lcfg 26 (ones s ++ [0]) (0 :: (ones n ++ [0, 0, 0]))

/-- The exact sum deducted by tests of divisors `2, ..., d + 1`. -/
def deduction (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => deduction n d + if d + 2 ∣ n then d + 2 else 0

/-- A single complete divisor test, including saturating subtraction when appropriate. -/
theorem test_step (n d s : ℕ) :
    Goes (testCfg n (d + 1) s) (testCfg n d (if d + 2 ∣ n then s - (d + 2) else s)) := by
  by_cases h : d + 2 ∣ n
  · have hr := count_divisor d n s [] [] h
    simp only [if_pos h, testCfg, countCfg] at hr ⊢
    convert hr using 1 <;> blank_tape
  · obtain ⟨e, he, hr⟩ := count_nondivisor n (d + 1) (ones s) [] h
    have he' : e = d := by omega
    subst e
    simp only [if_neg h, testCfg, countCfg] at hr ⊢
    convert hr using 1
    blank_tape

/-- The full descending divisor loop computes a saturating subtraction of the divisor sum. -/
theorem test_loop (d n s : ℕ) :
    Goes (testCfg n d s) (testCfg n 0 (s - deduction n d)) := by
  induction d generalizing s with
  | zero => exact ReachesM.refl _ _
  | succ d ih =>
    refine (test_step n d s).trans machine ?_
    have h := ih (if d + 2 ∣ n then s - (d + 2) else s)
    by_cases hd : d + 2 ∣ n <;> simpa [deduction, hd, Nat.sub_sub, Nat.add_comm] using h

/-- Testing modulus one finishes COUNT and enters the final accumulator comparison. -/
theorem test_final (n s : ℕ) : Goes (testCfg (n + 1) 0 s) (judgeCfg (n + 1) s) := by
  obtain ⟨p, u, hlen, _, hr⟩ := count_divisibility (n + 1) 0 (ones s) []
  have hp : p = 0 := by omega
  have hu : u = 0 := by omega
  subst p
  subst u
  refine hr.trans machine ?_
  have hf := final_entry n s [] []
  unfold judgeCfg
  convert hf using 1
  blank_tape

/-- A complete round on a positive candidate reaches the comparison state. -/
theorem round_to_judge (n : ℕ) :
    Goes (testCfg (n + 1) (n + 1) (2 * (n + 1)))
      (judgeCfg (n + 1) (2 * (n + 1) - deduction (n + 1) (n + 1))) :=
  (test_loop (n + 1) (n + 1) (2 * (n + 1))).trans machine (test_final n _)

/-- The initial source hole plus `n` source cells rebuilds `S = 2(n+1)` and modulus `n+2`. -/
theorem build_from_hole (n : ℕ) :
    Goes (cfg 32 [0] (ones n ++ [0, 0])) (testCfg (n + 1) (n + 1) (2 * (n + 1))) := by
  have hv := rebuild_visit 0 n 0 0 [] []
  have hr := rebuild_run n 1 1 2 [] []
  have he : cfg 31 (ones 1 ++ 0 :: ones 2) (ones n ++ 0 :: 0 :: ones 1) =
      rebuildCfg 1 n 1 2 [] [] := by
    unfold rebuildCfg
    blank_tape
  have hv' : Goes (cfg 32 [0] (ones n ++ [0, 0]))
      (cfg 31 (ones 1 ++ 0 :: ones 2) (ones n ++ 0 :: 0 :: ones 1)) := by
    convert hv using 1
    blank_tape
  rw [he] at hv'
  have h := hv'.trans machine hr
  have hs : 2 + 2 * n = 2 * (n + 1) := by omega
  simpa only [testCfg, Nat.add_comm 1 n, hs, List.append_nil] using h

/-- FINAL's nonhalting branches clear the old accumulator and begin the next odd candidate. -/
theorem judge_next (n s : ℕ) (hs : s ≠ 1) :
    Goes (judgeCfg (n + 1) s) (testCfg (n + 3) (n + 3) (2 * (n + 3))) := by
  have hbuild := build_from_hole (n + 2)
  suffices h : Goes (judgeCfg (n + 1) s) (cfg 32 [0] (ones (n + 2) ++ [0, 0])) from
    h.trans machine hbuild
  cases s with
  | zero =>
    have h := final_empty n [] [0, 0, 0]
    have he : judgeCfg (n + 1) 0 = lcfg 26 [0, 0] (0 :: (ones (n + 1) ++ [0, 0, 0])) := by
      apply lcfg_congr_left
      simp only [ones, List.replicate_zero, List.nil_append, ← ListBlank.cons_mk, blank_zero_cons]
    rw [he]
    convert h using 1
    blank_tape
  | succ s =>
    cases s with
    | zero => exact False.elim (hs rfl)
    | succ s =>
      have h := final_large s n [] [0, 0, 0]
      unfold judgeCfg
      convert h using 1
      blank_tape

/-- The blank-tape boot is an instance of the symbolic rebuilding theorem, not a sampled run. -/
theorem boot : Goes (Multi.init (by decide : 0 < 43)) (testCfg 1 1 2) := by
  have h : Goes (cfg 0 [] [0, 0, 0]) (cfg 32 [0] [0, 0]) := goR _ _ (by row)
  have he : Multi.init (k := 2) (by decide : 0 < 43) = cfg 0 [] [0, 0, 0] := by
    unfold Multi.init Tape.mk₁
    blank_tape
  rw [he]
  exact h.trans machine (build_from_hole 0)

end BBRank.OddPerfect43
