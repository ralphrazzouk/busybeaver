import BBRank.Oppermann28.Prime
import BBRank.Oppermann28.Tape

/-! The actual outer loop: composite candidates advance, prime candidates start the next quarter-square interval, and an exhausted composite candidate halts. The copy appends one cell per two cells of the left block (holes at its even positions). -/

namespace BBRank.Oppermann28

open Turing Multi
open M28 (machine)

/-- One hole visit: two cells of the left block are consumed and one cell appended to the counter. -/
theorem copy_visit (a b m c : ℕ) (L R : List Bit) :
    Goes (cfg H2 (ones a ++ 0 :: L)
        (ones (b + 2) ++ 0 :: (ones m ++ 0 :: (ones c ++ 0 :: 0 :: R))))
      (cfg H2 (ones (a + 2) ++ 0 :: L)
        (ones b ++ 0 :: (ones m ++ 0 :: (ones (c + 1) ++ 0 :: R)))) := by
  change Goes (cfg H2 (ones a ++ 0 :: L)
    (1 :: 1 :: (ones b ++ 0 :: (ones m ++ 0 :: (ones c ++ 0 :: 0 :: R))))) _
  rstepOp H2b 1
  rstepOp H3 0
  refine (scanR H3 1 (by rowOp) b _ _).trans machine ?_
  rstepOp H4 0
  refine (scanR H4 1 (by rowOp) m _ _).trans machine ?_
  rstepOp H5 0
  refine (scanR H5 1 (by rowOp) c _ _).trans machine ?_
  let K := ones b ++ 0 :: 1 :: (ones a ++ 0 :: L)
  change Goes (lcfg H5 (0 :: (ones c ++ 0 :: (ones m ++ 0 :: K))) (0 :: R)) _
  lstepOp H7 1
  refine (scanL H7 1 (by rowOp) c _ _).trans machine ?_
  lstepOp H8 0
  refine (scanL H8 1 (by rowOp) m _ _).trans machine ?_
  lstepOp H9 0
  refine (scanL H9 1 (by rowOp) b _ _).trans machine ?_
  rstepOp H2 1
  simp only [ones_cons]
  doneOp

/-- Holes at the even positions of a block of `2h + e` cells (`e ≤ 1`) append `h` cells; the arbitrary tail beyond the counter's blank separator is untouched. -/
theorem copy_run (h : ℕ) : ∀ (e : ℕ), e ≤ 1 → ∀ a m c (L R : List Bit),
    Goes (cfg H2 (ones a ++ 0 :: L)
        (ones (2 * h + e) ++ 0 :: (ones m ++ 0 :: (ones c ++ (zeros (h + 1) ++ R)))))
      (cfg G0 (0 :: (ones (a + (2 * h + e)) ++ 0 :: L))
        (ones m ++ 0 :: (ones (c + h) ++ 0 :: R))) := by
  induction h with
  | zero =>
    intro e he a m c L R
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · rstepOp G0 0
      simpa using ReachesM.refl machine (cfg G0 (0 :: (ones a ++ 0 :: L)) (ones m ++ 0 :: (ones c ++ 0 :: R)))
    · change Goes (cfg H2 (ones a ++ 0 :: L) (1 :: 0 :: (ones m ++ 0 :: (ones c ++ 0 :: R)))) _
      rstepOp H2b 1
      rstepOp G0 0
      simpa using ReachesM.refl machine (cfg G0 (0 :: (ones (a + 1) ++ 0 :: L)) (ones m ++ 0 :: (ones c ++ 0 :: R)))
  | succ h ih =>
    intro e he a m c L R
    rw [show 2 * (h + 1) + e = (2 * h + e) + 2 by omega]
    change Goes (cfg H2 (ones a ++ 0 :: L)
      (ones ((2 * h + e) + 2) ++ 0 :: (ones m ++ 0 :: (ones c ++ 0 :: 0 :: (zeros h ++ R))))) _
    refine (copy_visit a (2 * h + e) m c L _).trans machine ?_
    have hr := ih e he (a + 2) m (c + 1) L R
    have h1 : a + 2 + (2 * h + e) = a + (2 * h + e + 2) := by omega
    have h2 : c + 1 + h = c + (h + 1) := by omega
    rw [h1, h2] at hr
    exact hr

/-- The search configuration on tape `1^B 0 1^m 0 1^a`, at the first candidate cell. -/
def candCfg (B m a : ℕ) : Multi.Cfg 28 2 := cfg G0 (0 :: ones B) (ones m ++ 0 :: ones a)

theorem composite_next (B m a : ℕ) (hm : 2 ≤ m) (hp : ¬ Nat.Prime m) :
    Goes (candCfg B m (a + 1)) (candCfg B (m + 1) a) := by
  refine (composite_run m (ones B) (ones (a + 1)) hm hp).trans machine ?_
  unfold compCfg candCfg
  change Goes (lcfg Y (1 :: (ones (m + 1) ++ 0 :: ones B)) (ones a)) _
  lstepOp W 0
  refine (scanL W 1 (by rowOp) (m + 1) _ _).trans machine ?_
  rstepOp G0 0
  doneOp

theorem composite_halt (B m : ℕ) (hm : 2 ≤ m) (hp : ¬ Nat.Prime m) :
    Goes (candCfg B m 0) (compCfg m (ones B) []) ∧
      Multi.step machine (compCfg m (ones B) []) = none := by
  constructor
  · exact composite_run m (ones B) [] hm hp
  · simp [compCfg, Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows, Y]

/-- A prime fills the candidate separator, increments `B`, and appends one cell per two old `B` cells. -/
theorem prime_advance (B m a : ℕ) :
    Goes (primeCfg m (ones B) (ones a)) (candCfg (B + 1) (m + a + 1) (B / 2)) := by
  unfold primeCfg
  refine (scanL H8 1 (by rowOp) m _ _).trans machine ?_
  lstepOp H9 0
  have hb := scanL H9 1 (by rowOp) B [] (0 :: (ones m ++ 1 :: ones a))
  simp only [List.append_nil] at hb
  refine hb.trans machine ?_
  change Goes (cfg H9 [] (0 :: (ones B ++ 0 :: (ones m ++ 1 :: ones a)))) _
  rstepOp H2 1
  have hlist : ones m ++ 1 :: ones a = ones (m + a + 1) := by
    rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', ← List.replicate_add]
    congr 1
    omega
  rw [hlist]
  have h := copy_run (B / 2) (B % 2) (by omega) 1 (m + a + 1) 0 [] []
  rw [Nat.div_add_mod B 2] at h
  unfold candCfg
  have he : 1 + B = B + 1 := by omega
  rw [he] at h
  simp only [Nat.zero_add] at h
  convert h using 1 <;> blankOp

theorem prime_next (B m a : ℕ) (hm : 3 ≤ m) (hp : Nat.Prime m) :
    Goes (candCfg B m a) (candCfg (B + 1) (m + a + 1) (B / 2)) :=
  (prime_run m (ones B) (ones a) hm hp).trans machine (prime_advance B m a)

end BBRank.Oppermann28
