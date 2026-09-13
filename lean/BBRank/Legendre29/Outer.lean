import BBRank.Legendre29.Prime
import BBRank.Legendre29.Tape

/-! The actual outer loop: composite candidates advance, prime candidates start the next square interval, and an exhausted composite candidate halts. -/

namespace BBRank.Legendre29

open Turing Multi
open M29 (machine)

/-- The source hole travels right once, appending two cells to the interval counter. -/
theorem copy_visit (a b m c : ℕ) (L R : List Bit) :
    Goes (cfg 21 (ones a ++ 0 :: L)
        (ones (b + 1) ++ 0 :: (ones m ++ 0 :: (ones c ++ 0 :: 0 :: R))))
      (cfg 21 (ones (a + 1) ++ 0 :: L)
        (ones b ++ 0 :: (ones m ++ 0 :: (ones (c + 2) ++ R)))) := by
  change Goes (cfg 21 (ones a ++ 0 :: L)
    (1 :: (ones b ++ 0 :: (ones m ++ 0 :: (ones c ++ 0 :: 0 :: R))))) _
  rstep29 22 0
  refine (scanR 22 1 (by row29) b _ _).trans machine ?_
  rstep29 23 0
  refine (scanR 23 1 (by row29) m _ _).trans machine ?_
  rstep29 24 0
  refine (scanR 24 1 (by row29) c _ _).trans machine ?_
  rstep29 25 1
  let K := ones b ++ 0 :: (ones a ++ 0 :: L)
  change Goes (lcfg 25 (0 :: 1 :: (ones c ++ 0 :: (ones m ++ 0 :: K))) R) _
  lstep29 26 1
  refine (scanL 26 1 (by row29) (c + 1) _ _).trans machine ?_
  lstep29 27 0
  refine (scanL 27 1 (by row29) m _ _).trans machine ?_
  lstep29 28 0
  refine (scanL 28 1 (by row29) b _ _).trans machine ?_
  rstep29 21 1
  simp only [ones_cons]
  done29

/-- All old `B` cells are copied twice, with arbitrary untouched tape outside the work area. -/
theorem copy_run (b : ℕ) : ∀ a m c (L R : List Bit),
    Goes (cfg 21 (ones a ++ 0 :: L)
        (ones b ++ 0 :: (ones m ++ 0 :: (ones c ++ (zeros (2 * b + 1) ++ R)))))
      (cfg 0 (0 :: (ones (a + b) ++ 0 :: L))
        (ones m ++ 0 :: (ones (c + 2 * b) ++ 0 :: R))) := by
  induction b with
  | zero =>
    intro a m c L R
    rstep29 0 0
    simpa using ReachesM.refl machine (cfg 0 (0 :: (ones a ++ 0 :: L)) (ones m ++ 0 :: (ones c ++ 0 :: R)))
  | succ b ih =>
    intro a m c L R
    rw [show 2 * (b + 1) + 1 = (2 * b + 1) + 2 by omega]
    change Goes (cfg 21 (ones a ++ 0 :: L)
      (ones (b + 1) ++ 0 :: (ones m ++ 0 :: (ones c ++ 0 :: 0 :: (zeros (2 * b + 1) ++ R))))) _
    refine (copy_visit a b m c L _).trans machine ?_
    have h := ih (a + 1) m (c + 2) L R
    have he : c + 2 + 2 * b = c + 2 * (b + 1) := by omega
    simpa only [Nat.add_assoc, Nat.add_comm 1 b, he] using h

/-- The search configuration on tape `1^B 0 1^m 0 1^a`, at the first candidate cell. -/
def candCfg (B m a : ℕ) : Multi.Cfg 29 2 := cfg 0 (0 :: ones B) (ones m ++ 0 :: ones a)

theorem composite_next (B m a : ℕ) (hm : 1 ≤ m) (hp : ¬ Nat.Prime m) :
    Goes (candCfg B m (a + 1)) (candCfg B (m + 1) a) := by
  refine (composite_run m (ones B) (ones (a + 1)) hm hp).trans machine ?_
  unfold compCfg candCfg
  change Goes (lcfg 19 (1 :: (ones (m + 1) ++ 0 :: ones B)) (ones a)) _
  lstep29 20 0
  refine (scanL 20 1 (by row29) (m + 1) _ _).trans machine ?_
  rstep29 0 0
  done29

theorem composite_halt (B m : ℕ) (hm : 1 ≤ m) (hp : ¬ Nat.Prime m) :
    Goes (candCfg B m 0) (compCfg m (ones B) []) ∧
      Multi.step machine (compCfg m (ones B) []) = none := by
  constructor
  · exact composite_run m (ones B) [] hm hp
  · simp [compCfg, Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows]

/-- A prime fills the candidate separator, increments `B`, and copies all old `B` cells twice. -/
theorem prime_advance (B m a : ℕ) :
    Goes (primeCfg m (ones B) (ones a)) (candCfg (B + 1) (m + a + 1) (2 * B)) := by
  unfold primeCfg
  refine (scanL 27 1 (by row29) m _ _).trans machine ?_
  lstep29 28 0
  have hb := scanL 28 1 (by row29) B [] (0 :: (ones m ++ 1 :: ones a))
  simp only [List.append_nil] at hb
  refine hb.trans machine ?_
  change Goes (cfg 28 [] (0 :: (ones B ++ 0 :: (ones m ++ 1 :: ones a)))) _
  rstep29 21 1
  have hlist : ones m ++ 1 :: ones a = ones (m + a + 1) := by
    rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', ← List.replicate_add]
    congr 1
    omega
  rw [hlist]
  have h := copy_run B 1 (m + a + 1) 0 [] []
  unfold candCfg
  have he : 1 + B = B + 1 := by omega
  rw [he] at h
  simp only [Nat.zero_add] at h
  convert h using 1 <;> blank29

theorem prime_next (B m a : ℕ) (hp : Nat.Prime m) :
    Goes (candCfg B m a) (candCfg (B + 1) (m + a + 1) (2 * B)) :=
  (prime_run m (ones B) (ones a) hp).trans machine (prime_advance B m a)

end BBRank.Legendre29
