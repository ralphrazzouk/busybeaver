import BBRank.Brocard51.Repair
import BBRank.Brocard51.Guard
import BBRank.Brocard51.Multiply
import BBRank.Brocard51.Boot
import BBRank.Brocard.Program

/-! Complete symbolic square testing and factorial rounds for the repaired concrete table. -/

namespace BBRank.Brocard51
open Multi Turing
open M51 (machine)

def roundCfg (n f : ℕ) : Multi.Cfg 51 2 := cfg 1 (0 :: ones n) (0 :: 0 :: ones f)
def testCfg (n t r : ℕ) : Multi.Cfg 51 2 :=
  cfg 1 (0 :: ones n) (ones t ++ 0 :: (ones (t * (t + 1)) ++ 0 :: ones r))
def Hit (n f : ℕ) : Prop := 8 ≤ n ∧ ∃ m, f + 1 = m * m

theorem not_square_between (v k : ℕ) (h1 : k * k < v) (h2 : v < (k + 1) * (k + 1)) :
    ¬ ∃ m, v = m * m := by
  rintro ⟨m, hm⟩
  have hkm : k < m := by nlinarith
  have hmk : m < k + 1 := by nlinarith
  omega

/-- The suffix is strictly positive at every test entry. Its length decreases between passes, so the square test has no hidden infinite execution. -/
theorem test_result (n f : ℕ) (hn : 1 ≤ n) : ∀ r t, 0 < r → f = t * (t + 2) + r →
    (Hit n f → Stops (testCfg n t r)) ∧
    (¬ Hit n f → Runs (testCfg n t r) (roundCfg (n + 1) ((n + 1) * f))) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro t hr hf
    by_cases hmore : 2 * t + 3 < r
    · let s := r - (2 * t + 4)
      have he : r = 2 * t + 4 + s := by dsimp [s]; omega
      have hg : t * (t + 1) + 2 * t + 2 = (t + 1) * (t + 1 + 1) := by ring
      have hp : Runs (testCfg n t r) (testCfg n (t + 1) (s + 1)) := by
        unfold testCfg
        rw [he]
        simpa only [hg] using square_pass t (t * (t + 1)) s (ones n)
      have hf' : f = (t + 1) * (t + 1 + 2) + (s + 1) := by rw [hf, he]; ring
      obtain ⟨hh, ha⟩ := ih (s + 1) (by omega) (t + 1) (by omega) hf'
      exact ⟨fun hit => stops_of_runs hp (hh hit), fun nohit => hp.trans machine (ha nohit)⟩
    · by_cases he : r = 2 * t + 3
      · let u := t * (t + 1) + 2 * t + 2
        have hf' : f = t + u + 1 := by dsimp [u]; rw [hf, he]; ring
        have hs : ∃ m, f + 1 = m * m := ⟨t + 2, by rw [hf, he]; ring⟩
        have hp : Runs (testCfg n t r)
            (cfg 16 (ones (u + 1) ++ 0 :: (ones t ++ 0 :: ones n)) [0]) := by
          have h1 := square_holes t (t * (t + 1)) (0 :: ones n) [1, 1, 1]
          have h2 := exact_at_end (t * (t + 1) + 2 * t) (ones t ++ 0 :: ones n)
          have er : ones (2 * t) ++ [1, 1, 1] = ones r := by rw [he, ones_add]; rfl
          rw [er] at h1
          exact h1.trans machine h2
        refine ⟨fun hit => stops_of_runs hp (exact_halt n t u hit.1), fun nohit => ?_⟩
        have h8 : n < 8 := by by_contra h; exact nohit ⟨by omega, hs⟩
        have hmul := multiply n (t + u + 1) []
        simpa only [roundCfg, List.append_nil, ← hf'] using
          (hp.trans machine (exact_reject n t u hn h8)).trans machine hmul
      · have hlt : r < 2 * t + 3 := by omega
        have hns : ¬ ∃ m, f + 1 = m * m :=
          not_square_between (f + 1) (t + 1) (by nlinarith [hf]) (by nlinarith [hf])
        have hf' : t + t * (t + 1) + r = f := by nlinarith [hf]
        have hp : Runs (testCfg n t r) (cfg 35 [] (ones n ++ 0 :: (ones f ++ [0]))) := by
          have h := underflow n t 0 (t * (t + 1)) r (by omega) (by omega) hlt
          simpa only [testCfg, ones_zero, List.nil_append, Nat.zero_add, hf'] using h
        exact ⟨fun hit => False.elim (hns hit.2), fun _ => by
          simpa only [roundCfg, List.append_nil] using hp.trans machine (multiply n f [])⟩

/-- Exhaustive outcomes of a round with positive counter and payload. -/
theorem round_result (n f : ℕ) (hn : 1 ≤ n) (hf : 0 < f) :
    (Hit n f → Stops (roundCfg n f)) ∧
    (¬ Hit n f → Runs (roundCfg n f) (roundCfg (n + 1) ((n + 1) * f))) := by
  simpa only [testCfg, roundCfg, Nat.zero_mul, Nat.zero_add, ones_zero, List.nil_append] using
    test_result n f hn f 0 hf (by simp)

/-- The counter and payload stay n and n!, including all small-n rejections. -/
theorem factorial_round (n : ℕ) (hn : 1 ≤ n) :
    (BBRank.Brocard.CounterexampleAt n → Stops (roundCfg n n.factorial)) ∧
    (¬ BBRank.Brocard.CounterexampleAt n → Runs (roundCfg n n.factorial)
      (roundCfg (n + 1) (n + 1).factorial)) := by
  simpa only [Hit, BBRank.Brocard.CounterexampleAt, Nat.factorial_succ] using
    round_result n n.factorial hn (Nat.factorial_pos n)

/-- Arithmetic check of the known small solutions, independent of the machine guard. -/
theorem square_below_eight (n : ℕ) (hn : 1 ≤ n) (h8 : n < 8) :
    (∃ m, n.factorial + 1 = m * m) ↔ n ∈ ({4, 5, 7} : Finset ℕ) := by
  have ns : ∀ v k : ℕ, k * k < v → v < (k + 1) * (k + 1) → ∀ m, ¬ v = m * m :=
    fun v k h1 h2 m hm => not_square_between v k h1 h2 ⟨m, hm⟩
  interval_cases n
  · simp [Nat.factorial]; exact ns 2 1 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ns 3 1 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ns 7 2 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ⟨5, by norm_num⟩
  · simp [Nat.factorial]; exact ⟨11, by norm_num⟩
  · simp [Nat.factorial]; exact ns 721 26 (by norm_num) (by norm_num)
  · simp [Nat.factorial]; exact ⟨71, by norm_num⟩

end BBRank.Brocard51
