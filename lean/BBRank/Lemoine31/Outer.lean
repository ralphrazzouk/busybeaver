import BBRank.Lemoine31.Prime

/-!
# The actual outer loop of the 31-state Lemoine machine

Tape `1^p 0 1^q` (blank elsewhere) with `p + 2q = n`. The gadget tests `p`; its prime exit reads `q`'s first cell and continues as `g0` would on `q` (`XCfg`). The composite exits move the separator left and erase `p`'s first cell (`q += 1`, `p −= 2`), halting when `p` was `1`. Both blocks prime: `q` is copied destructively, twice, onto `p`'s left end and the composite action sets `q := 2` (`p := p + 2q − 2`, i.e. `n += 2`).
-/

namespace BBRank.Lemoine31

open Turing Multi
open M31 (machine)

/-! ## Blank tails -/

theorem mk_append_zeros (L : List Bit) (k : ℕ) : ListBlank.mk (L ++ zeros k) = ListBlank.mk L := by
  rw [← ListBlank.append_mk, blank_replicate, blank_append_nil]
theorem cfg_left_zeros (q : State) (L R : List Bit) (k : ℕ) : cfg q (L ++ zeros k) R = cfg q L R := by
  simp only [cfg, Tape.mk₂, mk_append_zeros]
theorem cfg_right_zeros (q : State) (L R : List Bit) (k : ℕ) : cfg q L (R ++ zeros k) = cfg q L R := by
  simp only [cfg, Tape.mk₂, mk_append_zeros]
theorem lcfg_right_zeros (q : State) (L R : List Bit) (k : ℕ) : lcfg q L (R ++ zeros k) = lcfg q L R := by
  simp only [lcfg, mk_append_zeros]

/-! ## Configurations -/

/-- Testing `p` on the tape `1^p 0 1^q`. -/
def PCfg (p q : ℕ) : Multi.Cfg 31 2 := cfg G0 [0] (ones p ++ 0 :: (ones q ++ zeros 2))
/-- Testing `q = q' + 1`, its first cell already read (entered from `PR` after `p` proved prime). -/
def XCfg (p q' : ℕ) : Multi.Cfg 31 2 := cfg G1 (1 :: 0 :: ones p) (ones q' ++ zeros 2)
/-- Both blocks prime, `q` copied: the composite-style exit with `q := 1` on `1^(p'+2) 0 1`, about to become `1^p' 0 1^2`. -/
def endCfg (p' : ℕ) : Multi.Cfg 31 2 := lcfg CL (ones (p' + 2)) (ones 2 ++ [0])
/-- The halt row `F3` on the erased first cell of `p = 1`, reached from a `p` test. -/
def haltP (q : ℕ) : Multi.Cfg 31 2 := cfg F3 [0, 0] (0 :: (ones (q + 1) ++ zeros 2))
/-- The halt row `F3` on the erased first cell of `p = 1`, reached from a `q` test. -/
def haltQ (q' : ℕ) : Multi.Cfg 31 2 := cfg F3 [0] (0 :: (ones (q' + 2) ++ zeros 2))

theorem haltP_step (q : ℕ) : Multi.step machine (haltP q) = none := by
  simp [haltP, Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows, F3]
theorem haltQ_step (q' : ℕ) : Multi.step machine (haltQ q') = none := by
  simp [haltQ, Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows, F3]

/-! ## The composite continuation after `CL` has been entered at `p`'s last cell -/

/-- From the composite exit of a `q` test (or of the copy's final `q := 1`): erase `p`'s last cell (already done by the `CL` row), walk to `p`'s first cell, erase it, enter the `p` test. -/
theorem comp_q_next (p q : ℕ) (R : List Bit) :
    Goes (lcfg CL (ones (p + 2)) (ones (q + 1) ++ 0 :: R))
      (cfg G0 [0, 0] (ones p ++ 0 :: (ones (q + 1) ++ 0 :: R))) := by
  change Goes (lcfg CL (1 :: ones (p + 1)) (ones (q + 1) ++ 0 :: R)) _
  lstepLm F2 0
  have hs := scanL F2 1 (by rowLm) (p + 1) [] (0 :: (ones (q + 1) ++ 0 :: R))
  simp only [List.append_nil] at hs
  refine hs.trans machine ?_
  change Goes (cfg F2 [] (0 :: 1 :: (ones p ++ 0 :: (ones (q + 1) ++ 0 :: R)))) _
  rstepLm F3 0
  rstepLm G0 0
  doneLm

theorem end_next (p' : ℕ) : Goes (endCfg p') (PCfg p' 2) := by
  unfold endCfg PCfg
  refine (comp_q_next p' 1 []).trans machine ?_
  castLm
  blankLm

/-! ## Transitions of a `p` test -/

/-- `p` prime: the prime exit reads `q`'s first cell and enters the `q` test. -/
theorem p_prime (p q' : ℕ) (hp : Nat.Prime p) : Goes (PCfg p (q' + 1)) (XCfg p q') := by
  unfold PCfg XCfg
  refine (prime_run p [] (ones (q' + 1) ++ zeros 2) hp).trans machine ?_
  unfold primeCfg
  change Goes (cfg PR (0 :: (ones p ++ [0])) (1 :: (ones q' ++ zeros 2))) _
  rstepLm G1 1
  castLm
  exact cfg_left_zeros G1 (1 :: 0 :: ones p) _ 1

/-- `p + 2` composite: `q += 1`, `p −= 2`. -/
theorem p_comp (p q : ℕ) (hp : ¬ Nat.Prime (p + 2)) : Goes (PCfg (p + 2) q) (PCfg p (q + 1)) := by
  unfold PCfg
  refine (composite_run (p + 2) [] (ones q ++ zeros 2) (by omega) hp).trans machine ?_
  unfold compCfg
  change Goes (cfg CL [] (0 :: 1 :: (ones (p + 2) ++ 0 :: (ones q ++ zeros 2)))) _
  rstepLm X5 0
  rstepLm CR2 0
  refine (scanR CR2 1 (by rowLm) (p + 2) _ _).trans machine ?_
  change Goes (lcfg CR2 (0 :: (ones (p + 2) ++ [0, 0])) (ones q ++ zeros 2)) _
  lstepLm CL 1
  change Goes (lcfg CL (1 :: (ones (p + 1) ++ [0, 0])) (ones (q + 1) ++ zeros 2)) _
  lstepLm F2 0
  refine (scanL F2 1 (by rowLm) (p + 1) _ _).trans machine ?_
  change Goes (cfg F2 [0] (0 :: 1 :: (ones p ++ 0 :: (ones (q + 1) ++ zeros 2)))) _
  rstepLm F3 0
  rstepLm G0 0
  castLm
  exact cfg_left_zeros G0 [0] _ 2

/-- `p = 1`: every `q` has failed; the machine halts. -/
theorem p_one_halt (q : ℕ) : Goes (PCfg 1 q) (haltP q) := by
  unfold PCfg haltP
  refine (composite_run 1 [] (ones q ++ zeros 2) le_rfl (by decide)).trans machine ?_
  unfold compCfg
  change Goes (cfg CL [] (0 :: 1 :: 1 :: 0 :: (ones q ++ zeros 2))) _
  rstepLm X5 0
  rstepLm CR2 0
  rstepLm CR2 1
  change Goes (lcfg CR2 (0 :: 1 :: [0, 0]) (ones q ++ zeros 2)) _
  lstepLm CL 1
  lstepLm F2 0
  change Goes (cfg F2 [0] (0 :: 0 :: (ones (q + 1) ++ zeros 2))) _
  rstepLm F3 0
  doneLm

/-! ## Transitions of a `q` test -/

/-- `q + 1` composite with `p + 2 ≥ 3`: `q += 1`, `p −= 2`. -/
theorem q_comp (p q' : ℕ) (hq : ¬ Nat.Prime (q' + 1)) : Goes (XCfg (p + 2) q') (PCfg p (q' + 2)) := by
  unfold XCfg
  refine (composite_run_g1 q' (ones (p + 2)) [0] hq).trans machine ?_
  unfold compCfg
  refine (comp_q_next p (q' + 1) [0]).trans machine ?_
  unfold PCfg
  castLm
  exact cfg_left_zeros G0 [0] _ 1

/-- `q + 1` composite with `p = 1`: halt. -/
theorem q_comp_halt (q' : ℕ) (hq : ¬ Nat.Prime (q' + 1)) : Goes (XCfg 1 q') (haltQ q') := by
  unfold XCfg haltQ
  refine (composite_run_g1 q' (ones 1) [0] hq).trans machine ?_
  unfold compCfg
  change Goes (lcfg CL [1] (ones (q' + 2) ++ [0, 0])) _
  lstepLm F2 0
  change Goes (cfg F2 [] (0 :: 0 :: (ones (q' + 2) ++ zeros 2))) _
  rstepLm F3 0
  doneLm

/-! ## Both prime: the destructive double copy of `q` onto `p` -/

/-- `j` cells of `q` remain, `p` has grown; the head is on `q`'s last remaining cell in `X2`. -/
def nextCfg (j p : ℕ) (Z : List Bit) : Multi.Cfg 31 2 := lcfg X2 (ones j ++ 0 :: ones p) Z

theorem next_visit (j p : ℕ) (Z : List Bit) : Goes (nextCfg (j + 1) p Z) (nextCfg j (p + 2) (0 :: Z)) := by
  unfold nextCfg
  change Goes (lcfg X2 (1 :: (ones j ++ 0 :: ones p)) Z) _
  lstepLm X3 0
  refine (scanL X3 1 (by rowLm) j _ _).trans machine ?_
  lstepLm X4 0
  have hs := scanL X4 1 (by rowLm) p [] (0 :: (ones j ++ 0 :: Z))
  simp only [List.append_nil] at hs
  refine hs.trans machine ?_
  change Goes (lcfg X4 [0] (ones p ++ 0 :: (ones j ++ 0 :: Z))) _
  lstepLm X5 1
  change Goes (cfg X5 [] (0 :: (ones (p + 1) ++ 0 :: (ones j ++ 0 :: Z)))) _
  rstepLm X6 1
  refine (scanR X6 1 (by rowLm) (p + 1) _ _).trans machine ?_
  rw [ones_snoc]
  rstepLm X1 0
  refine (scanR X1 1 (by rowLm) j _ _).trans machine ?_
  change Goes (lcfg X1 (0 :: (ones j ++ 0 :: ones (p + 2))) Z) _
  lstepLm X2 0
  doneLm

theorem next_run (j : ℕ) : ∀ p (Z : List Bit),
    Goes (nextCfg j p Z) (nextCfg 0 (p + 2 * j) (zeros j ++ Z)) := by
  induction j with
  | zero =>
    intro p Z
    simpa using ReachesM.refl machine (nextCfg 0 p Z)
  | succ j ih =>
    intro p Z
    refine (next_visit j p Z).trans machine ?_
    have h := ih (p + 2) (0 :: Z)
    rw [show p + 2 + 2 * j = p + 2 * (j + 1) by omega, zeros_cons] at h
    exact h

/-- `q' + 1` prime after `p`: copy `q` twice onto `p`, then `q := 1` and the composite-style exit at the new `p`'s last cell. -/
theorem q_prime (p q' : ℕ) (hq : Nat.Prime (q' + 1)) : Goes (XCfg p q') (endCfg (p + 2 * q')) := by
  unfold XCfg
  refine (prime_run_g1 q' (ones p) [0] hq).trans machine ?_
  unfold primeCfg
  change Goes (lcfg PR (0 :: 0 :: (ones (q' + 1) ++ 0 :: ones p)) []) _
  lstepLm X1 0
  lstepLm X2 0
  refine (next_run (q' + 1) p [0, 0]).trans machine ?_
  unfold nextCfg
  change Goes (cfg X2 (ones (p + 2 * (q' + 1))) (0 :: 0 :: (zeros q' ++ [0, 0]))) _
  rstepLm X7 0
  change Goes (lcfg X7 (0 :: 0 :: ones (p + 2 * (q' + 1))) (zeros q' ++ [0, 0])) _
  lstepLm COMP 1
  lstepLm CL 1
  unfold endCfg
  rw [show p + 2 * (q' + 1) = p + 2 * q' + 2 by omega,
    show ([0, 0] : List Bit) = zeros 2 from rfl, zeros_append]
  castLm
  change lcfg CL (ones (p + 2 * q' + 2)) (ones 2 ++ zeros (q' + 2)) = lcfg CL _ (ones 2 ++ zeros 1)
  rw [lcfg_right_zeros, lcfg_right_zeros]

end BBRank.Lemoine31
