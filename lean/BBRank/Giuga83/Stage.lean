import BBRank.Giuga83.Prime
import BBRank.Giuga83.Modulo
import BBRank.Giuga83.Cleanup

/-! Prime-divisor control flow: drop one quotient cell, reject q=1, test modulo d, shrink/install the marker, test modulo d-1, and clear scratch. -/
namespace BBRank.Giuga83
open Turing Multi
open M83 (machine)

theorem prime_drop (n d q : ℕ) :
    Goes (primeCfg (d + 2) (ones (n + 1) ++ 0 :: (ones (q + 1) ++ [0])) [])
      (cfg 53 [0, 0] (ones q ++ 0 :: (ones (n + 1) ++ 0 :: 0 :: (ones (d + 1) ++ [0])))) := by
  unfold primeCfg
  refine (scanL 49 1 (by row83) (d + 2) _ _).trans machine ?_
  rstep83 78 0
  change Goes (lcfg 78 (1 :: 0 :: (ones (n + 1) ++ 0 :: (ones (q + 1) ++ [0]))) (ones (d + 1) ++ [0])) _
  lstep83 50 0
  lstep83 51 0
  refine (scanL 51 1 (by row83) (n + 1) _ _).trans machine ?_
  lstep83 52 0
  refine (scanL 52 1 (by row83) (q + 1) _ _).trans machine ?_
  rstep83 50 0
  change Goes (cfg 50 [0] (1 :: (ones q ++ 0 :: (ones (n + 1) ++ 0 :: 0 :: (ones (d + 1) ++ [0]))))) _
  rstep83 53 0
  done83

/-- Prime candidates are rejected by the actual NONEMPTY/0 branch. -/
theorem prime_quotient_one (n d : ℕ) :
    Goes (primeCfg (d + 2) (ones (n + 1) ++ 0 :: (ones 1 ++ [0])) []) (rejectCfg (n + 1)) := by
  refine (prime_drop n d 0).trans machine ?_
  rstep83 74 0
  refine (scanR 74 1 (by row83) (n + 1) _ _).trans machine ?_
  rstep83 75 0
  have h := reject_clear n 0 0 (d + 1) 0
  convert h using 1
  blank83

/-- NONEMPTY/1 has exactly MOD/1's first transition. -/
theorem nonempty_mod (x n t : ℕ) :
    ∃ p u, p + u = t ∧ (p = 0 ↔ t + 1 ∣ x + 1) ∧
      Goes (cfg 53 [0, 0] (ones (x + 1) ++ 0 :: (ones n ++ 0 :: 0 :: (ones t ++ [0]))))
        (cfg 64 (0 :: (ones n ++ 0 :: (ones (x + 1) ++ [0, 0])))
          (ones p ++ 0 :: (ones u ++ [0]))) := by
  obtain ⟨p, u, hlen, hd, hr⟩ := mod_divisibility (x + 1) n t [0] []
  refine ⟨p, u, hlen, hd, ?_⟩
  apply goes_of_step_eq (b := modCfg 0 (x + 1) n 0 t [0] []) _ _ hr
  · simp [Multi.step, cfg, modCfg, Tape.mk₂, Tape.mk', machine_rows, rows, tr, ones, List.replicate_succ]
  · intro h
    have he := congrArg Multi.Cfg.q h
    exact (by decide : (54 : State) ≠ 64) he

/-- A nonzero modular remainder invokes the same complete cleanup as REJECT_D. -/
theorem mod_reject (n q p t : ℕ) (f : Bit) :
    Goes (cfg 64 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))
      (ones (p + 1) ++ 0 :: (ones t ++ [0, f]))) (rejectCfg (n + 1)) := by
  apply goes_of_step_eq (b := cfg 75 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))
    (ones (p + 1) ++ 0 :: (ones t ++ [0, f]))) _ _ (reject_clear n q (p + 1) t f)
  · simp [Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows, tr, ones, List.replicate_succ]
  · intro h
    have he := congrArg Multi.Cfg.q h
    exact (by decide : (75 : State) ≠ 1) he

/-- First success installs the marker and decreases the ring by one, without skipping the new divisor. -/
theorem first_mod_success (n q d : ℕ) :
    Goes (cfg 64 (0 :: (ones n ++ 0 :: (ones q ++ [0]))) (0 :: (ones (d + 1) ++ [0, 0])))
      (modCfg 0 q n 0 d [] [1, 0]) := by
  rstep83 65 0
  refine (scanR 65 1 (by row83) (d + 1) _ _).trans machine ?_
  rstep83 66 0
  change Goes (lcfg 66 (0 :: 0 :: (ones (d + 1) ++ 0 :: 0 :: (ones n ++ 0 :: (ones q ++ [0])))) []) _
  lstep83 67 0
  lstep83 72 1
  change Goes (lcfg 72 (1 :: (ones d ++ 0 :: 0 :: (ones n ++ 0 :: (ones q ++ [0])))) [1, 0]) _
  lstep83 68 0
  refine (scanL 68 1 (by row83) d _ _).trans machine ?_
  lstep83 69 0
  lstep83 70 0
  refine (scanL 70 1 (by row83) n _ _).trans machine ?_
  lstep83 71 0
  refine (scanL 71 1 (by row83) q _ _).trans machine ?_
  rstep83 54 0
  done83

/-- Second success erases the marker and the entire quotient, leaving clean DIV. -/
theorem second_mod_success (n q d : ℕ) :
    Goes (cfg 64 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0]))) (0 :: (ones d ++ [0, 1, 0])))
      (divCfg (n + 1) (d + 1)) := by
  rstep83 65 0
  refine (scanR 65 1 (by row83) d _ _).trans machine ?_
  rstep83 66 0
  change Goes (lcfg 66 (1 :: 0 :: (ones d ++ 0 :: 0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))) [0]) _
  lstep83 72 0
  lstep83 73 0
  refine (scanL 73 1 (by row83) d _ _).trans machine ?_
  lstep83 28 0
  refine (clear_quotient n q _).trans machine ?_
  unfold divCfg
  convert ReachesM.refl machine (cfg 10 [0] (ones (n + 1) ++ 0 :: 0 :: (ones d ++ [0]))) using 1
  blank83

end BBRank.Giuga83
