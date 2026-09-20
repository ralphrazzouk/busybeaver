import BBRank.Giuga82.Stage

/-! Total composition of the two distinct modular passes; neither condition is omitted. -/
namespace BBRank.Giuga82
open Turing Multi
open M82 (machine)

/-- The exact decision performed after recognizing a prime divisor. -/
def StageGood (d q : ℕ) : Prop := 1 < q ∧ d ∣ (q - 1) ∧ (d - 1) ∣ (q - 1)

instance (d q : ℕ) : Decidable (StageGood d q) :=
  inferInstanceAs (Decidable (1 < q ∧ d ∣ (q - 1) ∧ (d - 1) ∣ (q - 1)))

theorem two_mods (n x d : ℕ) :
    Goes (cfg 52 [0, 0] (ones (x + 1) ++ 0 :: (ones (n + 1) ++ 0 :: 0 :: (ones (d + 1) ++ [0]))))
      (if (d + 2 ∣ x + 1 ∧ d + 1 ∣ x + 1) then divCfg (n + 1) (d + 1) else rejectCfg (n + 1)) := by
  classical
  obtain ⟨p, u, hlen, hd, hr⟩ := nonempty_mod x (n + 1) (d + 1)
  refine hr.trans machine ?_
  by_cases hp : p = 0
  · subst p
    have hu : u = d + 1 := by omega
    subst u
    have hd1 : d + 2 ∣ x + 1 := hd.mp rfl
    have hf : Goes (cfg 63 (0 :: (ones (n + 1) ++ 0 :: (ones (x + 1) ++ [0, 0])))
        (ones 0 ++ 0 :: (ones (d + 1) ++ [0]))) (modCfg 0 (x + 1) (n + 1) 0 d [] [1, 0]) := by
      convert first_mod_success (n + 1) (x + 1) d using 1
      blank82
    refine hf.trans machine ?_
    obtain ⟨a, b, hlen2, hd2, hr2⟩ := mod_divisibility (x + 1) (n + 1) d [] [1, 0]
    refine hr2.trans machine ?_
    by_cases ha : a = 0
    · subst a
      have hb : b = d := by omega
      subst b
      rw [if_pos ⟨hd1, hd2.mp rfl⟩]
      exact second_mod_success n (x + 1) d
    · have hbad : ¬ (d + 2 ∣ x + 1 ∧ d + 1 ∣ x + 1) := fun h => ha (hd2.mpr h.2)
      rw [if_neg hbad]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      convert mod_reject n (x + 1) a b 1 using 1
      blank82
  · have hbad : ¬ (d + 2 ∣ x + 1 ∧ d + 1 ∣ x + 1) := fun h => hp (hd.mpr h.1)
    rw [if_neg hbad]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    convert mod_reject n (x + 1) p u 0 using 1
    blank82

/-- Total prime-divisor stage, with exact scratch cleanup on success and rejection. -/
theorem prime_stage (n d q : ℕ) (hq : 1 ≤ q) :
    Goes (primeCfg (d + 2) (ones (n + 1) ++ 0 :: (ones q ++ [0])) [])
      (if StageGood (d + 2) q then divCfg (n + 1) (d + 1) else rejectCfg (n + 1)) := by
  classical
  rcases q with _ | _ | q
  · omega
  · simpa [StageGood] using prime_quotient_one n d
  · have h := (prime_drop n d (q + 1)).trans machine (two_mods n q d)
    simpa [StageGood, Nat.add_assoc] using h

end BBRank.Giuga82
