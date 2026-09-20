import BBRank.Lemoine29.Prime

/-!
# The actual outer loop of the 29-state Lemoine machine

Tape `1^p 0 1^q` (blank elsewhere) with `p + 2q = n`. The gadget tests `p`; its prime exit steps right into `g0` on `q`'s first cell, and `g0`'s own row starts the `q` test (`XCfg`). The composite exits move the separator left and erase `p`'s first cell (`q += 1`, `p −= 2`), halting when `p` was `1`. Both blocks prime: `q`'s prime exit lands `g0` on the blank beyond `q`, which starts NEXT — the walk back `Z1 Z2` to `q`'s first cell, then the "unfail" loop `U2 U3 U1` turning `(p, q)` into `(p + 2, q − 1)` until `q` is exhausted, leaving `1^n`; the exhaustion row adds two cells and the composite path `V CL F2 F3` turns `1^(n+2)` into `1^(n−2) 0 11`, i.e. `n += 2` with `q := 2`.
-/

namespace BBRank.Lemoine29

open Turing Multi
open M29 (machine)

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
def PCfg (p q : ℕ) : Multi.Cfg 29 2 := cfg G0 [0] (ones p ++ 0 :: (ones q ++ zeros 2))
/-- Testing `q = q' + 1`, its first cell already read (entered from `g0` after `p` proved prime). -/
def XCfg (p q' : ℕ) : Multi.Cfg 29 2 := cfg G1 (1 :: 0 :: ones p) (ones q' ++ zeros 2)
/-- Both blocks prime, `q` unfailed into `p` and two cells added: the composite-style exit on `1^(p'+2) 11`, about to become `1^p' 0 1^2`. -/
def endCfg (p' : ℕ) : Multi.Cfg 29 2 := lcfg CL (ones (p' + 2)) (ones 2 ++ [0])
/-- The halt row `F3` on the erased first cell of `p = 1`, reached from a `p` test. -/
def haltP (q : ℕ) : Multi.Cfg 29 2 := cfg F3 [0, 0] (0 :: (ones (q + 1) ++ zeros 2))
/-- The halt row `F3` on the erased first cell of `p = 1`, reached from a `q` test. -/
def haltQ (q' : ℕ) : Multi.Cfg 29 2 := cfg F3 [0] (0 :: (ones (q' + 2) ++ zeros 2))

theorem haltP_step (q : ℕ) : Multi.step machine (haltP q) = none := by
  simp [haltP, Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows, F3]
theorem haltQ_step (q' : ℕ) : Multi.step machine (haltQ q') = none := by
  simp [haltQ, Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows, F3]

/-! ## The composite continuation after `CL` has been entered at `p`'s last cell -/

/-- From the composite exit of a `q` test (or of NEXT's exhaustion): erase `p`'s last cell (already done by the `CL` row), walk to `p`'s first cell, erase it, enter the `p` test. -/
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

/-- `p` prime: the prime exit lands `g0` on `q`'s first cell, whose own row enters the `q` test. -/
theorem p_prime (p q' : ℕ) (hp : Nat.Prime p) : Goes (PCfg p (q' + 1)) (XCfg p q') := by
  unfold PCfg XCfg
  refine (prime_run p [] (ones (q' + 1) ++ zeros 2) hp).trans machine ?_
  unfold primeCfg
  change Goes (cfg G0 (0 :: (ones p ++ [0])) (1 :: (ones q' ++ zeros 2))) _
  rstepLm G1 1
  castLm
  exact cfg_left_zeros G1 (1 :: 0 :: ones p) _ 1

/-- `p + 2` composite: `q += 1`, `p −= 2`. -/
theorem p_comp (p q : ℕ) (hp : ¬ Nat.Prime (p + 2)) : Goes (PCfg (p + 2) q) (PCfg p (q + 1)) := by
  unfold PCfg
  refine (composite_run (p + 2) [] (ones q ++ zeros 2) (by omega) hp).trans machine ?_
  unfold compCfg
  change Goes (cfg CL [] (0 :: 1 :: (ones (p + 2) ++ 0 :: (ones q ++ zeros 2)))) _
  rstepLm Z1 0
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
  rstepLm Z1 0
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

/-! ## Both prime: NEXT, the iterated inverse of the composite action -/

/-- The unfail loop's boundary: the separator has already been filled, so the tape is the single block `1^m 1^j` with `U2` on the first of the `j` cells still to be moved (`m = p + 1` for the pair `(p, j)`). -/
def unfailCfg (m j : ℕ) (Z : List Bit) : Multi.Cfg 29 2 := cfg U2 (ones m) (ones j ++ 0 :: Z)

/-- One unfail step: erase the cell under the head (the new separator), append one cell at the block's left end, walk back and fill the separator again: `(p, q) → (p + 2, q − 1)`. -/
theorem unfail_step (m j : ℕ) (Z : List Bit) : Goes (unfailCfg m (j + 1) Z) (unfailCfg (m + 2) j Z) := by
  unfold unfailCfg
  change Goes (lcfg U2 (1 :: ones m) (ones j ++ 0 :: Z)) _
  lstepLm U3 0
  have hs := scanL U3 1 (by rowLm) m [] (0 :: (ones j ++ 0 :: Z))
  simp only [List.append_nil] at hs
  refine hs.trans machine ?_
  change Goes (cfg U3 [] (0 :: (ones m ++ 0 :: (ones j ++ 0 :: Z)))) _
  rstepLm U1 1
  refine (scanR U1 1 (by rowLm) m _ _).trans machine ?_
  rstepLm U2 1
  rw [ones_snoc]
  doneLm

theorem unfail_run (j : ℕ) : ∀ m (Z : List Bit), Goes (unfailCfg m j Z) (unfailCfg (m + 2 * j) 0 Z) := by
  induction j with
  | zero =>
    intro m Z
    simpa using ReachesM.refl machine (unfailCfg m 0 Z)
  | succ j ih =>
    intro m Z
    refine (unfail_step m j Z).trans machine ?_
    have h := ih (m + 2) Z
    rwa [show m + 2 + 2 * j = m + 2 * (j + 1) by omega] at h

/-- Exhaustion: `U2` reads the blank beyond the block `1^(m+1)`, writes one more cell, and `V` steps back over it into `CL` on the block's old last cell. -/
theorem unfail_end (m : ℕ) (Z : List Bit) :
    Goes (unfailCfg (m + 1) 0 Z) (lcfg CL (ones m) (ones 2 ++ Z)) := by
  unfold unfailCfg
  change Goes (lcfg U2 (0 :: ones (m + 1)) Z) _
  lstepLm V 1
  change Goes (lcfg V (1 :: ones m) (1 :: Z)) _
  lstepLm CL 1
  doneLm

/-- `q' + 1` prime after `p`: walk back to `q`'s first cell, unfail `q' + 1` times, add two cells, and take the composite-style exit at the new `p`'s last cell. -/
theorem q_prime (p q' : ℕ) (hq : Nat.Prime (q' + 1)) : Goes (XCfg p q') (endCfg (p + 2 * q')) := by
  unfold XCfg
  refine (prime_run_g1 q' (ones p) [0] hq).trans machine ?_
  unfold primeCfg
  change Goes (lcfg G0 (0 :: 0 :: (ones (q' + 1) ++ 0 :: ones p)) []) _
  lstepLm Z1 0
  lstepLm Z2 0
  refine (scanL Z2 1 (by rowLm) (q' + 1) _ _).trans machine ?_
  change Goes (cfg Z2 (ones p) (0 :: (ones (q' + 1) ++ 0 :: [0]))) _
  rstepLm U2 1
  change Goes (unfailCfg (p + 1) (q' + 1) [0]) _
  refine (unfail_run (q' + 1) (p + 1) [0]).trans machine ?_
  rw [show p + 1 + 2 * (q' + 1) = (p + 2 * q' + 2) + 1 by omega]
  exact unfail_end (p + 2 * q' + 2) [0]

end BBRank.Lemoine29
