import BBRank.Legendre26.Macros

/-!
# The primality gadget's two travelling pointers

This is a direct port of the arithmetic idea in Leng's `Tm25/Prime.lean`, not an import of its machine-level conclusion. Every execution lemma here runs `M26.machine`, and the contexts remain untouched. The left pointer has modulus `la + lb + 1`; advancing the right pointer increments its residue. The gadget states are the 29's under the 26's indices (g10 = 9, g11 = 10, g12 = 11, g13 = 12, g6 = 5, g7 = 6, g8 = 7, g9 = 8).
-/

namespace BBRank.Legendre26

open Turing Multi
open M26 (machine)

def ptrCfg (la lb ra rb : ℕ) (L R : List Bit) : Multi.Cfg 26 2 :=
  cfg 9 (ones lb ++ 0 :: (ones la ++ 0 :: L))
    (1 :: (ones ra ++ 0 :: (ones rb ++ 0 :: R)))

/-- Advance the right pointer and return to the cell left of the temporary middle hole. -/
theorem pointer_out (la lb ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb ra (rb + 1) L R)
      (lcfg 5 (ones lb ++ 0 :: (ones la ++ 0 :: L))
        (1 :: (ones (ra + 1) ++ 0 :: (ones rb ++ 0 :: R)))) := by
  unfold ptrCfg
  rstep26 10 0
  refine (scanR 10 1 (by row26) ra _ _).trans machine ?_
  rstep26 11 1
  change Goes (lcfg 11 (1 :: 1 :: (ones ra ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))))
    (ones rb ++ 0 :: R)) _
  lstep26 12 0
  refine (scanL 12 1 (by row26) (ra + 1) _ _).trans machine ?_
  lstep26 5 1
  done26

theorem pointer_tick (la lb ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) ra (rb + 1) L R) (ptrCfg (la + 1) lb (ra + 1) rb L R) := by
  refine (pointer_out la (lb + 1) ra rb L R).trans machine ?_
  change Goes (lcfg 5 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstep26 6 0
  refine (sweepL 6 1 0 (by row26) lb _ _).trans machine ?_
  rstep26 8 1
  simp only [zeros_cons]
  change Goes (cfg 8 (1 :: (ones la ++ 0 :: L))
    (0 :: (zeros lb ++ 1 :: (ones (ra + 1) ++ 0 :: (ones rb ++ 0 :: R))))) _
  rstep26 9 0
  refine (sweepR 9 0 1 (by row26) lb _ _).trans machine ?_
  done26

/-- The wrap branch requires a nontrivial modulus; it never reads the cell before the block's left separator. -/
theorem pointer_wrap (la ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg (la + 1) 0 ra (rb + 1) L R) (ptrCfg 0 (la + 1) (ra + 1) rb L R) := by
  refine (pointer_out (la + 1) 0 ra rb L R).trans machine ?_
  lstep26 7 0
  refine (sweepL 7 1 0 (by row26) (la + 1) _ _).trans machine ?_
  rstep26 8 0
  change Goes (cfg 8 (0 :: L)
    (0 :: (zeros la ++ 0 :: 1 :: (ones (ra + 1) ++ 0 :: (ones rb ++ 0 :: R))))) _
  rstep26 9 0
  simp only [zeros_cons]
  refine (sweepR 9 0 1 (by row26) (la + 1) _ _).trans machine ?_
  done26

private theorem mod_succ_congr {x y d : ℕ} (h : x % d = y % d) :
    (x + 1) % d = (y + 1) % d := by rw [Nat.add_mod x, Nat.add_mod y, h]

/-- Traverse all remaining cells while maintaining the residue invariant. -/
theorem pointer_run (rb : ℕ) : ∀ la lb ra (L R : List Bit), 1 ≤ la + lb →
    (ra + 2) % (la + lb + 1) = (la + 1) % (la + lb + 1) →
    ∃ la' lb', la' + lb' = la + lb ∧
      (ra + rb + 2) % (la + lb + 1) = (la' + 1) % (la + lb + 1) ∧
      Goes (ptrCfg la lb ra rb L R) (ptrCfg la' lb' (ra + rb) 0 L R) := by
  induction rb with
  | zero =>
    intro la lb ra L R _ hm
    exact ⟨la, lb, rfl, by simpa using hm, by simpa using ReachesM.refl machine (ptrCfg la lb ra 0 L R)⟩
  | succ rb ih =>
    intro la lb ra L R hlen hm
    cases lb with
    | zero =>
      obtain ⟨la, rfl⟩ : ∃ k, la = k + 1 := ⟨la - 1, by omega⟩
      have hm' : (ra + 1 + 2) % (0 + (la + 1) + 1) = (0 + 1) % (0 + (la + 1) + 1) := by
        simp only [Nat.add_zero, Nat.mod_self] at hm
        have h := mod_succ_congr (x := ra + 2) (y := 0) (d := la + 2) (by simpa using hm)
        simpa only [Nat.zero_add, Nat.add_assoc] using h
      obtain ⟨a, b, hs, hm'', hr⟩ := ih 0 (la + 1) (ra + 1) L R (by omega) hm'
      refine ⟨a, b, by omega, ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm''
      · have h := (pointer_wrap la ra rb L R).trans machine hr
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    | succ lb =>
      have hm' : (ra + 1 + 2) % (la + 1 + lb + 1) = (la + 1 + 1) % (la + 1 + lb + 1) := by
        have h := mod_succ_congr hm
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      obtain ⟨a, b, hs, hm'', hr⟩ := ih (la + 1) lb (ra + 1) L R (by omega) hm'
      refine ⟨a, b, by omega, ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm''
      · have h := (pointer_tick la lb ra rb L R).trans machine hr
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end BBRank.Legendre26
