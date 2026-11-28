import BBRank.OddMultiperfect31.Macros

/-!
# The fixed-span divisor gadget's two travelling pointers

This is a direct port of the arithmetic idea in Leng's `Tm25/Prime.lean`, not an import of its machine-level conclusion. Every execution lemma here runs `M31.machine`, and the contexts remain untouched. The left pointer has modulus `la + lb + 1`; advancing the right pointer increments its residue.
-/

namespace BBRank.OddMultiperfect31

open Turing Multi
open M31 (machine)

def ptrCfg (la lb ra rb : ℕ) (L R : List Bit) : Multi.Cfg 31 2 :=
  cfg 7 (ones lb ++ 0 :: (ones la ++ 0 :: L))
    (1 :: (ones ra ++ 0 :: (ones rb ++ 0 :: R)))

/-- Advance the right pointer and return to the cell left of the temporary middle hole. -/
theorem pointer_out (la lb ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg la lb ra (rb + 1) L R)
      (lcfg 3 (ones lb ++ 0 :: (ones la ++ 0 :: L))
        (1 :: (ones (ra + 1) ++ 0 :: (ones rb ++ 0 :: R)))) := by
  unfold ptrCfg
  rstep31 8 0
  refine (scanR 8 1 (by row31) ra _ _).trans machine ?_
  rstep31 9 1
  change Goes (lcfg 9 (1 :: 1 :: (ones ra ++ 0 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))))
    (ones rb ++ 0 :: R)) _
  lstep31 10 0
  refine (scanL 10 1 (by row31) (ra + 1) _ _).trans machine ?_
  lstep31 3 1
  done31

theorem pointer_tick (la lb ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg la (lb + 1) ra (rb + 1) L R) (ptrCfg (la + 1) lb (ra + 1) rb L R) := by
  refine (pointer_out la (lb + 1) ra rb L R).trans machine ?_
  change Goes (lcfg 3 (1 :: (ones lb ++ 0 :: (ones la ++ 0 :: L))) _) _
  lstep31 4 0
  refine (sweepL 4 1 0 (by row31) lb _ _).trans machine ?_
  rstep31 6 1
  simp only [zeros_cons]
  change Goes (cfg 6 (1 :: (ones la ++ 0 :: L))
    (0 :: (zeros lb ++ 1 :: (ones (ra + 1) ++ 0 :: (ones rb ++ 0 :: R))))) _
  rstep31 7 0
  refine (sweepR 7 0 1 (by row31) lb _ _).trans machine ?_
  done31

/-- The wrap branch requires a nontrivial modulus; it never reads the cell before the block's left separator. -/
theorem pointer_wrap (la ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg (la + 1) 0 ra (rb + 1) L R) (ptrCfg 0 (la + 1) (ra + 1) rb L R) := by
  refine (pointer_out (la + 1) 0 ra rb L R).trans machine ?_
  lstep31 5 0
  refine (sweepL 5 1 0 (by row31) (la + 1) _ _).trans machine ?_
  rstep31 6 0
  change Goes (cfg 6 (0 :: L)
    (0 :: (zeros la ++ 0 :: 1 :: (ones (ra + 1) ++ 0 :: (ones rb ++ 0 :: R))))) _
  rstep31 7 0
  simp only [zeros_cons]
  refine (sweepR 7 0 1 (by row31) (la + 1) _ _).trans machine ?_
  done31

/-- The required modulus-one case: g8 reads the source separator and returns through g9/0, never the marker-installation branch. -/
theorem pointer_wrap_one (ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg 0 0 ra (rb + 1) L R) (ptrCfg 0 0 (ra + 1) rb L R) := by
  refine (pointer_out 0 0 ra rb L R).trans machine ?_
  lstep31 5 0
  rstep31 6 0
  rstep31 7 0
  done31

theorem pointer_wrap_all (la ra rb : ℕ) (L R : List Bit) :
    Goes (ptrCfg la 0 ra (rb + 1) L R) (ptrCfg 0 la (ra + 1) rb L R) := by
  cases la with
  | zero => exact pointer_wrap_one ra rb L R
  | succ la => exact pointer_wrap la ra rb L R

private theorem mod_succ_congr {x y d : ℕ} (h : x % d = y % d) :
    (x + 1) % d = (y + 1) % d := by rw [Nat.add_mod x, Nat.add_mod y, h]

/-- Traverse the suffix with the shifted residue invariant; no nontrivial-modulus hypothesis is required. -/
theorem pointer_run (rb : ℕ) : ∀ la lb ra (L R : List Bit),
    (ra + 1) % (la + lb + 1) = (la + 1) % (la + lb + 1) →
    ∃ la' lb', la' + lb' = la + lb ∧
      (ra + rb + 1) % (la + lb + 1) = (la' + 1) % (la + lb + 1) ∧
      Goes (ptrCfg la lb ra rb L R) (ptrCfg la' lb' (ra + rb) 0 L R) := by
  induction rb with
  | zero =>
    intro la lb ra L R hm
    exact ⟨la, lb, rfl, by simpa using hm, by simpa using ReachesM.refl machine (ptrCfg la lb ra 0 L R)⟩
  | succ rb ih =>
    intro la lb ra L R hm
    cases lb with
    | zero =>
      have hm' : (ra + 1 + 1) % (0 + la + 1) = (0 + 1) % (0 + la + 1) := by
        simp only [Nat.add_zero, Nat.mod_self] at hm
        have h := mod_succ_congr (x := ra + 1) (y := 0) (d := la + 1) (by simpa using hm)
        simpa only [Nat.zero_add] using h
      obtain ⟨a, b, hs, hm'', hr⟩ := ih 0 la (ra + 1) L R hm'
      refine ⟨a, b, by omega, ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm''
      · have h := (pointer_wrap_all la ra rb L R).trans machine hr
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    | succ lb =>
      have hm' : (ra + 1 + 1) % (la + 1 + lb + 1) = (la + 1 + 1) % (la + 1 + lb + 1) := by
        have h := mod_succ_congr hm
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      obtain ⟨a, b, hs, hm'', hr⟩ := ih (la + 1) lb (ra + 1) L R hm'
      refine ⟨a, b, by omega, ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm''
      · have h := (pointer_tick la lb ra rb L R).trans machine hr
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end BBRank.OddMultiperfect31
