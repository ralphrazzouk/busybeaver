import BBRank.Zaremba76.Halts

/-! The exported statement. `ZarembaBound5` is Zaremba's conjecture with bound `5` in Euclidean-quotient form: every denominator `d ≥ 2` admits a numerator `b` with `1 ≤ b < d` such that the Euclidean algorithm on `(d, b)` has all non-final quotients at most `5`, final quotient at most `6`, and final divisor `1`. Since a terminating continued fraction `[q₁; …, qₙ]` with `qₙ ≥ 2` has the alternative expansion `[q₁; …, qₙ - 1, 1]`, this is the same as `gcd(d, b) = 1` with some continued-fraction expansion of `b/d` having all partial quotients at most `5`; that reformulation is stated here only informally and is not part of the proved theorem. -/
namespace BBRank.Zaremba76

/-- Zaremba's conjecture with bound `5`, in Euclidean-quotient form. -/
def ZarembaBound5 : Prop := ∀ d, 2 ≤ d → ∃ b, 1 ≤ b ∧ b < d ∧ EuclidOk d b

/-- The actual frozen 76-state table halts from the blank tape iff Zaremba's conjecture with bound `5` fails. -/
theorem halts_iff_not_zaremba :
    Multi.Halts M76.machine (by decide : 0 < 76) ↔ ¬ ZarembaBound5 := by
  classical
  rw [halts_iff]
  unfold ZarembaBound5
  push_neg
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, fun b hb hbd he => h b hb hbd ((ok_iff_euclidOk hb hbd).mpr he)⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, fun b hb hbd hok => h b hb hbd ((ok_iff_euclidOk hb hbd).mp hok)⟩

theorem nonhalts_iff_zaremba :
    ¬ Multi.Halts M76.machine (by decide : 0 < 76) ↔ ZarembaBound5 := by
  classical
  rw [halts_iff_not_zaremba, not_not]

end BBRank.Zaremba76
