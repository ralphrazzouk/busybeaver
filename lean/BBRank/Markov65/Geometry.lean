import BBRank.Markov65.OuterStep

/-! Canonical arithmetic geometry. The gap parameter is one less than the actual number of zeros before capacity, so capacity is always z²+z+3. -/

namespace BBRank.Markov65
open Turing Multi
open M65 (machine)
open Arithmetic

def gapval (z x : ℕ) : ℕ := z ^ 2 - (qval z x + aval z x)
def arithCfg (z x : ℕ) (h : Bit) : Multi.Cfg 65 2 :=
  candidateCfg z (qval z x) (aval z x) (gapval z x) h

def roundCfg (z : ℕ) (h : Bit) : Multi.Cfg 65 2 :=
  cfg 49 (0 :: 0 :: (ones z ++ [0])) (zeros ((z - 1) ^ 2) ++ [1, h])

theorem gap_balance {z x : ℕ} (hx : 1 ≤ x) (hc : Cutoff z x) :
    qval z x + aval z x + gapval z x = z ^ 2 := by
  have ha := aval_add_of_cutoff hc
  have hs : x ≤ x ^ 2 := by nlinarith
  have hq : qval z x ≤ coef z * x ^ 2 := Nat.mul_le_mul_left _ hs
  unfold gapval
  omega

theorem gap_one {z : ℕ} (hz : 2 ≤ z) : gapval z 1 = 0 := by
  have ha := aval_add_of_cutoff (cutoff_one hz)
  simp only [pow_one, one_pow, Nat.mul_one] at ha
  unfold gapval
  rw [qval_one]
  omega

/-- An entire round entry, including reconstruction of z², extension to the canonical capacity, clearing h, and initial positive-T growth. -/
theorem round_enter (z : ℕ) (hz : 2 ≤ z) (h : Bit) :
    Goes (roundCfg z h) (arithCfg z 1 0) := by
  have hz' : z - 1 + 1 = z := by omega
  have hnpos : 1 ≤ (z - 1) ^ 2 := by nlinarith
  have hn : (z - 1) ^ 2 - 1 + 1 = (z - 1) ^ 2 := by omega
  have hsquare : (z - 1) ^ 2 - 1 + 2 * z = z ^ 2 := by nlinarith only [hz', hn]
  have hr := reconstruct (z - 1) ((z - 1) ^ 2 - 1) h [] []
  rw [hz', hn, hsquare] at hr
  have hp : roundCfg z h = cfg 49 (0 :: 0 :: (ones z ++ [0]))
      (zeros ((z - 1) ^ 2) ++ 1 :: h :: (zeros (2 * z) ++ [])) := by
    simpa only [roundCfg, List.append_nil, List.cons_append, List.append_assoc,
      List.replicate_zero] using
      (cfg_pad 49 (0 :: 0 :: (ones z ++ [0])) (zeros ((z - 1) ^ 2) ++ [1, h]) 0 (2 * z)).symm
  rw [hp]
  refine hr.trans machine ?_
  have ht : 3 * (z - 1) + 1 = coef z := by unfold coef; omega
  have ha : aval z 1 + coef z = z ^ 2 := by simpa using aval_add_of_cutoff (cutoff_one hz)
  have hg := growth_success (z - 1) 0 (aval z 1) [] [1, 0]
  rw [hz', ht, ha] at hg
  simpa only [arithCfg, candidateCfg, gap_one hz, qval_one, Nat.zero_add,
    List.replicate_zero, List.nil_append] using hg

/-- The promoted blank boot joins the canonical round-two entry. -/
theorem blank_round : Goes (Multi.init (by decide : 0 < 65)) (roundCfg 2 0) := by
  have hb : bootCfg = roundCfg 2 0 := by
    exact (cfg_pad 49 [0, 0, 1, 1] [0, 1] 1 1).symm
  exact boot_reaches.cast machine hb

theorem gap_succ {z x : ℕ} (hx : 1 ≤ x) (hc : Cutoff z x) (hc' : Cutoff z (x + 1)) :
    gapval z (x + 1) = gapval z x + 2 * qval z x := by
  have h0 := gap_balance hx hc
  have h1 := gap_balance (show 1 ≤ x + 1 by omega) hc'
  have ha := aval_succ_add ((cutoff_succ_iff hc).mp hc')
  have hq := qval_succ z x
  omega

/-- Canonical successful advancement reaches exactly x+1 and preserves the old hit bit. -/
theorem arith_advance_success (z x : ℕ) (h : Bit) (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) (hc' : Cutoff z (x + 1)) :
    Goes (cleanAdvance (qval z x) (aval z x) (gapval z x) h (ones z ++ [0]) [])
      (arithCfg z (x + 1) h) := by
  have hbound := (cutoff_succ_iff hc).mp hc'
  have ha := aval_succ_add hbound
  have hz' : z - 1 + 1 = z := by omega
  have ht : 3 * (z - 1) + 1 = coef z := by unfold coef; omega
  have hr := advance_update (z - 1) (qval z x) (aval z (x + 1)) (gapval z x) h [] []
  rw [hz', ht, ha] at hr
  simpa only [arithCfg, candidateCfg, qval_succ, gap_succ hx hc hc'] using hr

/-- Canonical underflow erases all Q/A data, grows Z once, and leaves precisely z² zeros before the old capacity marker. -/
theorem arith_advance_failure (z x : ℕ) (h : Bit) (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) (hc' : ¬ Cutoff z (x + 1)) :
    Goes (cleanAdvance (qval z x) (aval z x) (gapval z x) h (ones z ++ [0]) [])
      (roundCfg (z + 1) h) := by
  have hbound : aval z x < 2 * qval z x + coef z :=
    Nat.lt_of_not_ge (fun hh => hc' ((cutoff_succ_iff hc).mpr hh))
  have hq := qval_ge_four hz hx
  have heq : qval z x - 1 + 1 = qval z x := by omega
  have hz' : z - 1 + 1 = z := by omega
  have ht : 3 * (z - 1) + 1 = coef z := by unfold coef; omega
  have hr := advance_underflow (z - 1) (qval z x - 1) (aval z x) (gapval z x) h [] []
    (by simpa only [heq, ht] using hbound)
  have hbal := gap_balance hx hc
  have hg : qval z x - 1 + aval z x + gapval z x + 1 = z ^ 2 := by omega
  rw [heq, hz', hg, show z - 1 + 2 = z + 1 by omega] at hr
  simpa only [roundCfg, Nat.add_sub_cancel] using hr

/-- Canonical zero first hit takes the special separator return and exits the round; the generic saturated pass is not silently substituted for that path. -/
theorem arith_zero_first (z x : ℕ) (hz : 2 ≤ z) (hx : 1 ≤ x) (hc : Cutoff z x)
    (ha : aval z x = 0) : Goes (arithCfg z x 0) (roundCfg (z + 1) 1) := by
  have hq := qval_ge_four hz hx
  have heq : qval z x - 1 + 1 = qval z x := by omega
  have hz' : z - 1 + 1 = z := by omega
  have hr := canonical_zero_first (z - 1) (qval z x - 1) (gapval z x)
  rw [heq, hz', show z - 1 + 2 = z + 1 by omega] at hr
  have hb := gap_balance hx hc
  have hg : qval z x - 1 + 1 + gapval z x = z ^ 2 := by omega
  have hj : zeros (qval z x - 1) ++ 0 :: (zeros (gapval z x) ++ [1, 1]) = zeros (z ^ 2) ++ [1, 1] := by
    rw [zeros_cons, ← List.append_assoc, ← List.replicate_add, hg]
  simpa only [arithCfg, ha, roundCfg, Nat.add_sub_cancel, hj] using hr

end BBRank.Markov65
