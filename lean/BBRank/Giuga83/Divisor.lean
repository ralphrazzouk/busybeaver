import BBRank.Giuga83.PrimeStage
import BBRank.Giuga83.Division
import BBRank.Core.Determinism

/-! One complete divisor decision, including composite and nondivisor skips. -/
namespace BBRank.Giuga83
open Turing Multi
open M83 (machine)

/-- A divisor passes if it is irrelevant, or its prime-divisor stage passes. -/
def Pass (n d : ℕ) : Prop := Nat.Prime d → d ∣ n → StageGood d (n / d)
instance (n d : ℕ) : Decidable (Pass n d) :=
  inferInstanceAs (Decidable (Nat.Prime d → d ∣ n → StageGood d (n / d)))

theorem div_prime_entry (d : ℕ) (L R : List Bit) :
    Goes (cfg 23 (0 :: L) (0 :: (ones (d + 1) ++ 0 :: R)))
      (cfg 0 (0 :: L) (ones (d + 2) ++ 0 :: R)) := by
  rstep83 24 1
  change Goes (lcfg 24 (1 :: 1 :: 0 :: L) (ones d ++ 0 :: R)) _
  lstep83 0 1
  done83

/-- Total transition from divisor d+2 to d+1, unless the candidate is rejected. -/
theorem divisor_step (n d : ℕ) :
    Goes (divCfg (n + 1) (d + 2))
      (if Pass (n + 1) (d + 2) then divCfg (n + 1) (d + 1) else rejectCfg (n + 1)) := by
  obtain ⟨p, u, q, hlen, hd, hcount, hq, hr⟩ := div_divisibility (n + 1) (d + 1) []
  have hs : Goes (divCfg (n + 1) (d + 2))
      (cfg 23 (0 :: (ones (n + 1) ++ 0 :: (ones q ++ [0])))
        (ones p ++ 0 :: (ones u ++ [0]))) := by
    convert hr using 1
    simp only [divCfg, divWork, Nat.add_sub_cancel, Nat.zero_add, List.replicate_zero, List.nil_append]
    blank83
  refine hs.trans machine ?_
  by_cases hp : p = 0
  · subst p
    have hu : u = d + 1 := by omega
    subst u
    have hdiv : d + 2 ∣ n + 1 := hd.mp rfl
    have hqe : q = (n + 1) / (d + 2) := hq rfl
    have hqpos : 1 ≤ q := by
      by_contra h
      have hz : q = 0 := by omega
      simp [hz] at hcount
    refine (div_prime_entry d _ []).trans machine ?_
    by_cases hprime : Nat.Prime (d + 2)
    · refine (prime_run (d + 2) _ [] hprime).trans machine ?_
      simpa only [Pass, if_pos hprime, hprime, hdiv, true_implies, hqe] using prime_stage n d q hqpos
    · rw [if_pos (show Pass (n + 1) (d + 2) from fun h => False.elim (hprime h))]
      refine (composite_run (d + 2) _ [] (by omega) hprime).trans machine ?_
      have h := shrink_full n q d []
      convert h using 1
      unfold divCfg
      blank83
  · have hnd : ¬ d + 2 ∣ n + 1 := fun h => hp (hd.mpr h)
    rw [if_pos (show Pass (n + 1) (d + 2) from fun _ h => False.elim (hnd h))]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have he : p + u = d := by omega
    have h := skip_nondivisor n q p u []
    rw [he] at h
    convert h using 1
    unfold divCfg
    blank83

/-- The unique accepting endpoint halts after exactly two transitions in Multi's convention. -/
theorem accept_two (L R : List Bit) :
    steps machine 2 (some (cfg 23 L (0 :: 0 :: R))) = none := by
  have h1 := stepR (q := 23) (q' := 24) (a := 0) (w := 1) L (0 :: R) (by row83)
  have h2 : Multi.step machine (cfg 24 (1 :: L) (0 :: R)) = none := by
    simp [Multi.step, cfg, Tape.mk₂, Tape.mk', machine_rows, rows, tr]
  rw [steps_succ, Option.some_bind, h1, steps_succ, Option.some_bind, h2, steps_zero]

/-- All positive source lengths reach the accepting endpoint when the ring has length one. -/
theorem divisor_one (n : ℕ) : ∃ m, steps machine m (some (divCfg (n + 1) 1)) = none := by
  have h := div_run (n + 1) 0 0 0 0 []
  have hz : rotate (n + 1) 0 0 = (0, 0) := by
    have he := (rotate_spec (n + 1) 0 0).1
    exact Prod.ext (by omega) (by omega)
  rw [hz] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨2 + m, ?_⟩
  have he : divCfg (n + 1) 1 = divWork 0 (n + 1) 0 0 0 [] := by
    unfold divCfg divWork
    blank83
  rw [he, steps_add, hm]
  exact accept_two _ _

end BBRank.Giuga83
