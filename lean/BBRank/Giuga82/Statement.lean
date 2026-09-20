import BBRank.Giuga82.Halts
import BBRank.Giuga.Arithmetic

/-! The concrete 82-state machine and the conventional power-sum statement, joined through the independently proved prime-divisor criterion. -/
namespace BBRank.Giuga82

/-- Definitional agreement between the machine predicate and the arithmetic criterion. -/
theorem machineCriterion_iff_divisorCriterion (n : ℕ) :
    MachineCriterion n ↔ BBRank.Giuga.DivisorCriterion n := Iff.rfl

/-- Main target: the actual frozen 82-state table halts exactly on a composite divisor-criterion witness. -/
theorem halts_iff_divisor_witness :
    Multi.Halts M82.machine (by decide : 0 < 82) ↔
      ∃ n : ℕ, 2 ≤ n ∧ ¬ Nat.Prime n ∧ BBRank.Giuga.DivisorCriterion n := by
  simpa only [machineCriterion_iff_divisorCriterion] using halts_iff_witness

theorem halts_iff_not_divisorConjecture :
    Multi.Halts M82.machine (by decide : 0 < 82) ↔ ¬ BBRank.Giuga.DivisorConjecture := by
  classical
  rw [halts_iff_divisor_witness]
  unfold BBRank.Giuga.DivisorConjecture
  push_neg
  exact ⟨fun ⟨n, hn, hnp, hc⟩ => ⟨n, hn, hc, hnp⟩,
    fun ⟨n, hn, hc, hnp⟩ => ⟨n, hn, hnp, hc⟩⟩

theorem nonhalts_iff_divisorConjecture :
    ¬ Multi.Halts M82.machine (by decide : 0 < 82) ↔ BBRank.Giuga.DivisorConjecture := by
  classical
  rw [halts_iff_not_divisorConjecture, not_not]

/-- Full blank-tape halting equivalence for Giuga's power-sum conjecture. -/
theorem halts_iff_not_giuga :
    Multi.Halts M82.machine (by decide : 0 < 82) ↔ ¬ BBRank.Giuga.GiugaConjecture := by
  rw [halts_iff_not_divisorConjecture, BBRank.Giuga.divisorConjecture_iff_giugaConjecture]

theorem nonhalts_iff_giuga :
    ¬ Multi.Halts M82.machine (by decide : 0 < 82) ↔ BBRank.Giuga.GiugaConjecture := by
  classical
  rw [halts_iff_not_giuga, not_not]

end BBRank.Giuga82
