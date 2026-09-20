import BBRank.Giuga82.Tape

/-! The travelling-hole initializer restores every source cell and allocates exactly one ring cell per source cell. Arbitrary contexts are retained. -/
namespace BBRank.Giuga82
open Turing Multi
open M82 (machine)


/-- One copy visit, using one fresh blank beyond the ring. -/
theorem copy_visit (a b c : ℕ) (L R : List Bit) :
    Goes (cfg 3 (ones a ++ 0 :: L) (ones (b + 1) ++ 0 :: (ones c ++ 0 :: R)))
      (cfg 3 (ones (a + 1) ++ 0 :: L) (ones b ++ 0 :: (ones (c + 1) ++ R))) := by
  change Goes (cfg 3 _ (1 :: (ones b ++ 0 :: (ones c ++ 0 :: R)))) _
  rstep82 4 0
  refine (scanR 4 1 (by row82) b _ _).trans machine ?_
  rstep82 5 0
  refine (scanR 5 1 (by row82) c _ _).trans machine ?_
  change Goes (lcfg 5 (0 :: (ones c ++ 0 :: (ones b ++ 0 :: (ones a ++ 0 :: L)))) R) _
  lstep82 6 1
  refine (scanL 6 1 (by row82) c _ _).trans machine ?_
  lstep82 7 0
  refine (scanL 7 1 (by row82) b _ _).trans machine ?_
  rstep82 3 1
  simp only [ones_cons]
  done82

/-- Total copy pass, without a finite execution bound. -/
theorem copy_run (b : ℕ) : ∀ a c (L R : List Bit),
    Goes (cfg 3 (ones a ++ 0 :: L) (ones b ++ 0 :: (ones c ++ (zeros b ++ R))))
      (cfg 3 (ones (a + b) ++ 0 :: L) (0 :: (ones (c + b) ++ R))) := by
  induction b with
  | zero => intro a c L R; simpa using ReachesM.refl machine (cfg 3 (ones a ++ 0 :: L) (0 :: (ones c ++ R)))
  | succ b ih =>
    intro a c L R
    refine (copy_visit a b c L (zeros b ++ R)).trans machine ?_
    have h := ih (a + 1) (c + 1) L R
    simpa only [Nat.add_assoc, Nat.add_comm 1 b] using h

/-- The `BOOT1/1` overlay is entered on the first cell of a nonempty copied block. -/
theorem copy_finish (n : ℕ) (L R : List Bit) :
    Goes (cfg 3 (ones (n + 1) ++ 0 :: L) (0 :: (ones (n + 1) ++ 0 :: R)))
      (cfg 10 (0 :: L) (ones (n + 1) ++ 0 :: 0 :: (ones n ++ 0 :: R))) := by
  rstep82 1 0
  change Goes (lcfg 1 (1 :: 0 :: (ones (n + 1) ++ 0 :: L)) (ones n ++ 0 :: R)) _
  lstep82 8 0
  lstep82 9 0
  refine (scanL 9 1 (by row82) (n + 1) _ _).trans machine ?_
  rstep82 10 0
  done82

/-- Clean DIV entry: zero quotient and pointer zero in a ring of length `d`. -/
def divCfg (n d : ℕ) : Multi.Cfg 82 2 :=
  cfg 10 [0] (ones n ++ 0 :: 0 :: (ones (d - 1) ++ [0]))

/-- Initialization on an isolated nonempty source, with genuinely infinite blank tails. -/
theorem init_copy (n : ℕ) :
    Goes (cfg 3 [0] (ones (n + 1) ++ [0])) (divCfg (n + 1) (n + 1)) := by
  have hc := copy_run (n + 1) 0 0 [] [0]
  simp only [Nat.zero_add] at hc
  have h := hc.trans machine (copy_finish n [] [])
  convert h using 1
  blank82

end BBRank.Giuga82
