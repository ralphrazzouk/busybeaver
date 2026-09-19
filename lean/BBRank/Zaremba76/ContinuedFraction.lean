import BBRank.Zaremba76.Statement

/-! # Continued-fraction form of the exported Zaremba statement

`EuclidOk d b` is stated through the Euclidean algorithm. Here it is connected to the conventional form: `b/d` (with `1 ≤ b < d`) is coprime and *some* finite regular continued-fraction expansion of `b/d` has every partial quotient at most `5`. A rational strictly between `0` and `1` has exactly two finite expansions, `[0; q₁, …, qₙ]` with `qₙ ≥ 2` (the Euclidean one, `cfQuotients`) and `[0; q₁, …, qₙ − 1, 1]` (`cfAlt`), which is why a final Euclidean quotient of `6` is admissible. -/
namespace BBRank.Zaremba76

/-- The Euclidean quotient list of `(d, b)` after the leading `0`: `d / b`, then the quotients of `(b, d % b)`. Empty for `b = 0`. -/
def cfQuotients (d b : ℕ) : List ℕ :=
  if h : 0 < b then d / b :: cfQuotients b (d % b) else []
termination_by b
decreasing_by all_goals (simp_wf; exact Nat.mod_lt _ h)

theorem cfQuotients_pos {d b : ℕ} (hb : 0 < b) :
    cfQuotients d b = d / b :: cfQuotients b (d % b) := by
  rw [cfQuotients, dif_pos hb]

theorem cfQuotients_zero (d : ℕ) : cfQuotients d 0 = [] := by
  rw [cfQuotients, dif_neg (lt_irrefl 0)]

/-- The alternative expansion: the last quotient `q` becomes `q − 1, 1`. -/
def cfAlt (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | [q] => [q - 1, 1]
  | q :: rest => q :: cfAlt rest

/-- Some finite expansion of `b/d` has all partial quotients at most `5`. -/
def CFBounded5 (d b : ℕ) : Prop :=
  (∀ q ∈ cfQuotients d b, q ≤ 5) ∨ (∀ q ∈ cfAlt (cfQuotients d b), q ≤ 5)

theorem cfAlt_cons_cons (q q' : ℕ) (rest : List ℕ) :
    cfAlt (q :: q' :: rest) = q :: cfAlt (q' :: rest) := rfl

theorem all_cons {q : ℕ} {l : List ℕ} :
    (∀ x ∈ q :: l, x ≤ 5) ↔ q ≤ 5 ∧ ∀ x ∈ l, x ≤ 5 := by
  simp only [List.mem_cons, forall_eq_or_imp]

/-- `EuclidOk` agrees with coprimality plus a bounded expansion, by induction on the divisor. -/
theorem euclidOk_iff_gcd_cf (n : ℕ) : ∀ d b, b ≤ n → 1 ≤ b → b < d →
    (EuclidOk d b ↔ Nat.gcd d b = 1 ∧ CFBounded5 d b) := by
  induction n with
  | zero => intro d b hb hb1 _; omega
  | succ n ih =>
    intro d b hbn hb1 hbd
    have hb : 0 < b := hb1
    rw [euclidOk_unfold hb]
    by_cases hmod : d % b = 0
    · -- terminal step: `b ∣ d`
      rw [if_pos hmod]
      have hdvd : b ∣ d := Nat.dvd_of_mod_eq_zero hmod
      have hgcd : Nat.gcd d b = b := by rw [Nat.gcd_comm]; exact Nat.gcd_eq_left hdvd
      unfold CFBounded5
      rw [cfQuotients_pos hb, hmod, cfQuotients_zero, hgcd]
      simp only [cfAlt, List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq, forall_eq_or_imp]
      constructor
      · rintro ⟨rfl, h6⟩
        refine ⟨rfl, ?_⟩
        by_cases h5 : d / 1 ≤ 5
        · exact Or.inl h5
        · exact Or.inr ⟨by omega, by norm_num⟩
      · rintro ⟨rfl, h⟩
        refine ⟨rfl, ?_⟩
        rcases h with h | ⟨h, _⟩ <;> omega
    · -- non-terminal step
      rw [if_neg hmod]
      have hr : 0 < d % b := Nat.pos_of_ne_zero hmod
      have hrb : d % b < b := Nat.mod_lt d hb
      have ih' := ih b (d % b) (by omega) hr hrb
      have hgcd : Nat.gcd d b = Nat.gcd b (d % b) := by
        rw [Nat.gcd_comm d b, Nat.gcd_rec, Nat.gcd_comm]
      unfold CFBounded5 at ih' ⊢
      rw [cfQuotients_pos hb, hgcd]
      have htail : ∃ q' rest, cfQuotients b (d % b) = q' :: rest := by
        rw [cfQuotients_pos hr]; exact ⟨_, _, rfl⟩
      obtain ⟨q', rest, he⟩ := htail
      rw [he] at ih' ⊢
      rw [cfAlt_cons_cons]
      simp only [all_cons] at ih' ⊢
      constructor
      · rintro ⟨h5, hE⟩
        obtain ⟨hg, hcf⟩ := ih'.mp hE
        refine ⟨hg, ?_⟩
        rcases hcf with hcf | hcf
        · exact Or.inl ⟨h5, hcf⟩
        · exact Or.inr ⟨h5, hcf⟩
      · rintro ⟨hg, hcf⟩
        rcases hcf with ⟨h5, hcf⟩ | ⟨h5, hcf⟩
        · exact ⟨h5, ih'.mpr ⟨hg, Or.inl hcf⟩⟩
        · exact ⟨h5, ih'.mpr ⟨hg, Or.inr hcf⟩⟩

/-- Conventional form: every `d ≥ 2` has a coprime `1 ≤ b < d` whose fraction `b/d` admits a finite continued-fraction expansion with all partial quotients at most `5`. -/
def ZarembaCF5 : Prop := ∀ d, 2 ≤ d → ∃ b, 1 ≤ b ∧ b < d ∧ Nat.gcd d b = 1 ∧ CFBounded5 d b

theorem zarembaBound5_iff_cf : ZarembaBound5 ↔ ZarembaCF5 := by
  unfold ZarembaBound5 ZarembaCF5
  constructor
  · intro h d hd
    obtain ⟨b, hb, hbd, he⟩ := h d hd
    exact ⟨b, hb, hbd, (euclidOk_iff_gcd_cf b d b le_rfl hb hbd).mp he⟩
  · intro h d hd
    obtain ⟨b, hb, hbd, hg, hc⟩ := h d hd
    exact ⟨b, hb, hbd, (euclidOk_iff_gcd_cf b d b le_rfl hb hbd).mpr ⟨hg, hc⟩⟩

/-- The actual 76-state table halts iff the conventional continued-fraction statement fails. -/
theorem halts_iff_not_zarembaCF :
    Multi.Halts M76.machine (by decide : 0 < 76) ↔ ¬ ZarembaCF5 := by
  rw [halts_iff_not_zaremba, zarembaBound5_iff_cf]

end BBRank.Zaremba76
