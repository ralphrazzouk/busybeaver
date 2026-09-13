import BBRank.Markov.Conjecture

/-!
# Arithmetic for the 65-state Markov gap search

This file is independent of the machine table. All subtractions in the register formulas are natural-number (saturating) subtractions. The equivalences below use the global ordered `MarkovTriple` and do not assume `MarkovUniqueness`.
-/

namespace BBRank.Markov65.Arithmetic

/-- The coefficient of the diagonal term after substituting `y = x + u`. -/
def coef (z : ℕ) : ℕ := 3 * z - 2

def qval (z x : ℕ) : ℕ := coef z * x

def aval (z x : ℕ) : ℕ := z ^ 2 - coef z * x ^ 2

/-- The outer search only visits diagonal terms at most `z²`. -/
def Cutoff (z x : ℕ) : Prop := coef z * x ^ 2 ≤ z ^ 2

/-- A root on the increasing half of the gap parabola. -/
def GapHit (q a : ℕ) : Prop := ∃ u : ℕ, 2 * u ≤ q ∧ a = u * (q - u)

instance (z x : ℕ) : Decidable (Cutoff z x) := by
  unfold Cutoff
  infer_instance

theorem gapHit_iff_bounded (q a : ℕ) :
    GapHit q a ↔ ∃ u ∈ Finset.range (q / 2 + 1), a = u * (q - u) := by
  simp only [GapHit, Finset.mem_range]
  constructor
  · rintro ⟨u, hu, ha⟩
    exact ⟨u, by omega, ha⟩
  · rintro ⟨u, hu, ha⟩
    exact ⟨u, by omega, ha⟩

instance (q a : ℕ) : Decidable (GapHit q a) :=
  decidable_of_iff _ (gapHit_iff_bounded q a).symm

theorem coef_add_two {z : ℕ} (hz : 2 ≤ z) : coef z + 2 = 3 * z := by
  unfold coef
  omega

theorem coef_ge_four {z : ℕ} (hz : 2 ≤ z) : 4 ≤ coef z := by
  unfold coef
  omega

theorem qval_add_two_mul {z : ℕ} (hz : 2 ≤ z) (x : ℕ) :
    qval z x + 2 * x = 3 * z * x := by
  calc
    qval z x + 2 * x = (coef z + 2) * x := by unfold qval; ring
    _ = 3 * z * x := by rw [coef_add_two hz]

theorem aval_add_of_cutoff {z x : ℕ} (hc : Cutoff z x) :
    aval z x + coef z * x ^ 2 = z ^ 2 :=
  Nat.sub_add_cancel hc

theorem cutoff_x_le_z {z x : ℕ} (hz : 2 ≤ z) (hc : Cutoff z x) : x ≤ z := by
  have ht := coef_ge_four hz
  have hm : x ^ 2 ≤ coef z * x ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  unfold Cutoff at hc
  nlinarith

theorem qval_ge_coef {z x : ℕ} (hx : 1 ≤ x) : coef z ≤ qval z x :=
  Nat.le_mul_of_pos_right _ hx

theorem qval_ge_four {z x : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x) : 4 ≤ qval z x :=
  le_trans (coef_ge_four hz) (qval_ge_coef hx)

/-- A uniform margin keeps a searched root away from the top of the parabola. -/
theorem discriminant_margin {z x : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) : 4 * aval z x + 16 ≤ (qval z x) ^ 2 := by
  have ha := aval_add_of_cutoff hc
  have hq := qval_ge_coef (z := z) hx
  have hqq := Nat.mul_self_le_mul_self hq
  have htx : coef z ≤ coef z * x ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith)
  have ht := congrArg (fun n : ℕ => n ^ 2) (coef_add_two hz)
  have hzz : 4 ≤ z ^ 2 := by nlinarith
  nlinarith only [ha, hqq, htx, ht, hzz]

/-- Cancellation form of the gap polynomial, avoiding truncated subtraction. -/
theorem gap_add_square {q u : ℕ} (hu : u ≤ q) :
    u * (q - u) + u * u = q * u := by
  calc
    u * (q - u) + u * u = u * ((q - u) + u) := by ring
    _ = q * u := by rw [Nat.sub_add_cancel hu]; ring

theorem gap_strictMono {q u v : ℕ} (huv : u < v) (hv : 2 * v ≤ q) :
    u * (q - u) < v * (q - v) := by
  have huq : u ≤ q := by omega
  have hvq : v ≤ q := by omega
  have hu := gap_add_square huq
  have hw := gap_add_square hvq
  have hp : (0 : ℤ) < ((v : ℤ) - u) * ((q : ℤ) - u - v) :=
    mul_pos (by omega) (by omega)
  zify at hu hw ⊢
  nlinarith only [hu, hw, hp]

theorem gap_root_unique {q a u v : ℕ} (hu : 2 * u ≤ q) (hv : 2 * v ≤ q)
    (hau : a = u * (q - u)) (hav : a = v * (q - v)) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have := gap_strictMono h hv
    omega
  · exact h
  · have := gap_strictMono h hu
    omega

/-- An ordered candidate is on the increasing half even before checking its equation. -/
theorem ordered_gap_half {z x y : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) : 2 * (y - x) ≤ qval z x := by
  have hq := qval_add_two_mul hz x
  have hm : 3 * z ≤ 3 * z * x := Nat.le_mul_of_pos_right _ hx
  omega

/-- Substitution identity without a cutoff hypothesis. -/
theorem shifted_balance {z x u : ℕ} (hz : 2 ≤ z) (hu : u ≤ qval z x) :
    x * x + (x + u) * (x + u) + coef z * x ^ 2 + u * (qval z x - u) =
      3 * x * (x + u) * z := by
  calc
    _ = (coef z + 2) * x * x + 2 * x * u +
        (u * (qval z x - u) + u * u) := by ring
    _ = (coef z + 2) * x * x + 2 * x * u + qval z x * u := by
      rw [gap_add_square hu]
    _ = (coef z + 2) * x * (x + u) := by unfold qval; ring
    _ = _ := by rw [coef_add_two hz]; ring

theorem markov_equation_iff_balance {z x u : ℕ} (hz : 2 ≤ z) (hu : u ≤ qval z x) :
    x * x + (x + u) * (x + u) + z * z = 3 * x * (x + u) * z ↔
      z ^ 2 = coef z * x ^ 2 + u * (qval z x - u) := by
  have hb := shifted_balance hz hu
  constructor <;> intro h <;> nlinarith only [hb, h]

theorem markov_equation_iff_gap {z x u : ℕ} (hz : 2 ≤ z) (hc : Cutoff z x)
    (hu : u ≤ qval z x) :
    x * x + (x + u) * (x + u) + z * z = 3 * x * (x + u) * z ↔
      aval z x = u * (qval z x - u) := by
  rw [markov_equation_iff_balance hz hu]
  have ha := aval_add_of_cutoff hc
  omega

/-- At the ordered endpoint, the gap polynomial has already reached the target. -/
theorem endpoint_gap_ge_aval {z x : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) : aval z x ≤ (z - x) * (qval z x - (z - x)) := by
  have hxz := cutoff_x_le_z hz hc
  have hh := ordered_gap_half hz hx hxz (le_refl z)
  have hb := shifted_balance hz (show z - x ≤ qval z x by omega)
  rw [Nat.add_sub_of_le hxz] at hb
  have ha := aval_add_of_cutoff hc
  have hxx := Nat.mul_self_le_mul_self hxz
  have hm : 3 * z * z ≤ x * (3 * z * z) := Nat.le_mul_of_pos_left _ hx
  nlinarith only [hb, ha, hxx, hm]

/-- The half-parabola condition implies the missing ordered bound `x + u ≤ z`. -/
theorem gap_root_ordered {z x u : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x)
    (hc : Cutoff z x) (hu : 2 * u ≤ qval z x)
    (ha : aval z x = u * (qval z x - u)) : x + u ≤ z := by
  have hxz := cutoff_x_le_z hz hc
  have he := endpoint_gap_ge_aval hz hx hc
  by_contra hn
  have hlt : z - x < u := by omega
  have hm := gap_strictMono hlt hu
  omega

theorem markovTriple_iff_gap {z x u : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x) :
    MarkovTriple x (x + u) z ↔
      Cutoff z x ∧ 2 * u ≤ qval z x ∧ aval z x = u * (qval z x - u) := by
  constructor
  · rintro ⟨_, _, hyz, heq⟩
    have hh := ordered_gap_half hz hx (Nat.le_add_right x u) hyz
    simp only [Nat.add_sub_cancel_left] at hh
    have hb := (markov_equation_iff_balance hz (show u ≤ qval z x by omega)).mp heq
    have hc : Cutoff z x := by unfold Cutoff; omega
    exact ⟨hc, hh, (markov_equation_iff_gap hz hc (by omega)).mp heq⟩
  · rintro ⟨hc, hu, ha⟩
    exact ⟨hx, Nat.le_add_right x u, gap_root_ordered hz hx hc hu ha,
      (markov_equation_iff_gap hz hc (by omega)).mpr ha⟩

theorem markovTriple_cutoff {z x y : ℕ} (hz : 2 ≤ z) (h : MarkovTriple x y z) :
    Cutoff z x := by
  have he : x + (y - x) = y := Nat.add_sub_of_le h.2.1
  have hg := (markovTriple_iff_gap (u := y - x) hz h.1).mp (by simpa [he] using h)
  exact hg.1

/-- The outer cutoff and the inner finite gap search recognize exactly the ordered triples. -/
theorem existsMarkovTriple_iff {z x : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x) :
    (∃ y, MarkovTriple x y z) ↔ Cutoff z x ∧ GapHit (qval z x) (aval z x) := by
  constructor
  · rintro ⟨y, h⟩
    have he : x + (y - x) = y := Nat.add_sub_of_le h.2.1
    have hg := (markovTriple_iff_gap (u := y - x) hz hx).mp (by simpa [he] using h)
    exact ⟨hg.1, y - x, hg.2⟩
  · rintro ⟨hc, u, hu, ha⟩
    exact ⟨x + u, (markovTriple_iff_gap hz hx).mpr ⟨hc, hu, ha⟩⟩

theorem markovTriple_y_unique {z x y y' : ℕ} (hz : 2 ≤ z)
    (h : MarkovTriple x y z) (h' : MarkovTriple x y' z) : y = y' := by
  have he : x + (y - x) = y := Nat.add_sub_of_le h.2.1
  have he' : x + (y' - x) = y' := Nat.add_sub_of_le h'.2.1
  have hg := (markovTriple_iff_gap (u := y - x) hz h.1).mp (by simpa [he] using h)
  have hg' := (markovTriple_iff_gap (u := y' - x) hz h'.1).mp (by simpa [he'] using h')
  have := gap_root_unique hg.2.1 hg'.2.1 hg.2.2 hg'.2.2
  omega

/-- The coefficient update is exact, with no cutoff requirement. -/
theorem qval_succ (z x : ℕ) : qval z (x + 1) = qval z x + coef z := by
  unfold qval
  ring

theorem diagonal_succ (z x : ℕ) :
    coef z * (x + 1) ^ 2 = coef z * x ^ 2 + (2 * qval z x + coef z) := by
  unfold qval
  ring

/-- Both subtractions are saturating, so this identity also holds after underflow. -/
theorem aval_succ_sub (z x : ℕ) :
    aval z (x + 1) = (aval z x - 2 * qval z x) - coef z := by
  unfold aval
  rw [diagonal_succ]
  omega

/-- The literal update used by the gap search; `max` with zero is redundant over `ℕ`. -/
theorem aval_succ (z x : ℕ) :
    aval z (x + 1) = max (aval z x - 2 * qval z x) 0 - coef z := by
  simpa using aval_succ_sub z x

theorem cutoff_succ_iff {z x : ℕ} (hc : Cutoff z x) :
    Cutoff z (x + 1) ↔ 2 * qval z x + coef z ≤ aval z x := by
  have ha := aval_add_of_cutoff hc
  unfold Cutoff
  rw [diagonal_succ]
  omega

/-- Successful subtraction preserves the uncapped residual equation. -/
theorem aval_succ_add {z x : ℕ} (h : 2 * qval z x + coef z ≤ aval z x) :
    aval z (x + 1) + 2 * qval z x + coef z = aval z x := by
  rw [aval_succ_sub]
  omega

/-- Every earlier `x` satisfies the cutoff if a later one does. -/
theorem cutoff_mono {z x x' : ℕ} (hxx : x ≤ x') (hc : Cutoff z x') : Cutoff z x := by
  have hs : x ^ 2 ≤ x' ^ 2 := by simpa [pow_two] using Nat.mul_self_le_mul_self hxx
  exact le_trans (Nat.mul_le_mul_left (coef z) hs) hc

theorem no_cutoff_after_underflow {z x x' : ℕ} (hc : Cutoff z x)
    (hf : aval z x < 2 * qval z x + coef z) (hxx : x < x') : ¬ Cutoff z x' := by
  intro hc'
  have hn := (cutoff_succ_iff hc).mp (cutoff_mono (by omega) hc')
  omega

theorem no_markovTriple_after_underflow {z x x' y : ℕ} (hz : 2 ≤ z)
    (hc : Cutoff z x) (hf : aval z x < 2 * qval z x + coef z) (hxx : x < x') :
    ¬ MarkovTriple x' y z := by
  intro h
  exact no_cutoff_after_underflow hc hf hxx (markovTriple_cutoff hz h)

/-- Reformulation of the global conjecture as uniqueness of the outer-loop hit. -/
theorem markovUniqueness_iff_gap :
    MarkovUniqueness ↔ ∀ z x x', 2 ≤ z → 1 ≤ x → 1 ≤ x' →
      (Cutoff z x ∧ GapHit (qval z x) (aval z x)) →
      (Cutoff z x' ∧ GapHit (qval z x') (aval z x')) → x = x' := by
  constructor
  · intro h z x x' hz hx hx' hg hg'
    obtain ⟨y, hy⟩ := (existsMarkovTriple_iff hz hx).mpr hg
    obtain ⟨y', hy'⟩ := (existsMarkovTriple_iff hz hx').mpr hg'
    exact (h z x y x' y' hy hy').1
  · intro h z x y x' y' ht ht'
    by_cases hz : 2 ≤ z
    · have hx := h z x x' hz ht.1 ht'.1
        ((existsMarkovTriple_iff hz ht.1).mp ⟨y, ht⟩)
        ((existsMarkovTriple_iff hz ht'.1).mp ⟨y', ht'⟩)
      subst x'
      exact ⟨rfl, markovTriple_y_unique hz ht ht'⟩
    · obtain ⟨hx, hxy, hyz, _⟩ := ht
      obtain ⟨hx', hxy', hyz', _⟩ := ht'
      constructor <;> omega

/-- A counterexample needs two different outer indices, not two roots at one index. -/
theorem counterexampleAt_iff_gap {z : ℕ} (hz : 2 ≤ z) :
    CounterexampleAt z ↔ ∃ x x', 1 ≤ x ∧ 1 ≤ x' ∧ x ≠ x' ∧
      (Cutoff z x ∧ GapHit (qval z x) (aval z x)) ∧
      (Cutoff z x' ∧ GapHit (qval z x') (aval z x')) := by
  constructor
  · intro hc
    obtain ⟨p, hp, p', hp', hne⟩ := Finset.one_lt_card.mp hc
    have ht := markovPairs_mem.mp hp
    have ht' := markovPairs_mem.mp hp'
    have hx : p.1 ≠ p'.1 := by
      intro he
      have hs : MarkovTriple p.1 p'.2 z := by simpa [he] using ht'
      exact hne (Prod.ext he (markovTriple_y_unique hz ht hs))
    exact ⟨p.1, p'.1, ht.1, ht'.1, hx,
      (existsMarkovTriple_iff hz ht.1).mp ⟨p.2, ht⟩,
      (existsMarkovTriple_iff hz ht'.1).mp ⟨p'.2, ht'⟩⟩
  · rintro ⟨x, x', hx, hx', hne, hg, hg'⟩
    obtain ⟨y, hy⟩ := (existsMarkovTriple_iff hz hx).mpr hg
    obtain ⟨y', hy'⟩ := (existsMarkovTriple_iff hz hx').mpr hg'
    apply Finset.one_lt_card.mpr
    refine ⟨(x, y), markovPairs_mem.mpr hy, (x', y'), markovPairs_mem.mpr hy', ?_⟩
    intro he
    exact hne (congrArg Prod.fst he)

theorem coef_succ {z : ℕ} (hz : 2 ≤ z) : coef (z + 1) = coef z + 3 := by
  unfold coef
  omega

theorem qval_one (z : ℕ) : qval z 1 = coef z := by
  simp [qval]

/-- Every round starts with a valid outer index. -/
theorem cutoff_one {z : ℕ} (hz : 2 ≤ z) : Cutoff z 1 := by
  have ht := coef_add_two hz
  have hp : (0 : ℤ) ≤ ((z : ℤ) - 1) * ((z : ℤ) - 2) :=
    mul_nonneg (by omega) (by omega)
  unfold Cutoff
  norm_num
  zify at ht ⊢
  nlinarith only [ht, hp]

theorem aval_one {z : ℕ} (hz : 2 ≤ z) : aval z 1 = (z - 1) * (z - 2) := by
  have ha := aval_add_of_cutoff (cutoff_one hz)
  have ht := coef_add_two hz
  norm_num at ha
  have hz1 : 1 ≤ z := by omega
  zify [hz, hz1] at ha ht ⊢
  nlinarith only [ha, ht]

/-- The initial residual increases by `2z-2` when advancing to the next round. -/
theorem aval_one_succ {z : ℕ} (hz : 2 ≤ z) :
    aval (z + 1) 1 = aval z 1 + (2 * z - 2) := by
  have ha := aval_add_of_cutoff (cutoff_one hz)
  have hb := aval_add_of_cutoff (cutoff_one (show 2 ≤ z + 1 by omega))
  rw [coef_succ hz] at hb
  have hs : (2 * z - 2) + 2 = 2 * z := Nat.sub_add_cancel (by omega)
  norm_num at ha hb
  nlinarith only [ha, hb, hs]

/-- The successive amounts consumed by the inner loop are `q-1, q-3, …`. -/
def stride (q k : ℕ) : ℕ := q - (2 * k + 1)

def strideSum (q k : ℕ) : ℕ := ∑ i ∈ Finset.range k, stride q i

theorem stride_succ (q k : ℕ) : stride q (k + 1) = stride q k - 2 := by
  unfold stride
  omega

theorem gap_succ {q k : ℕ} (hk : 2 * k + 1 ≤ q) :
    (k + 1) * (q - (k + 1)) = k * (q - k) + stride q k := by
  have h0 := gap_add_square (show k ≤ q by omega)
  have h1 := gap_add_square (show k + 1 ≤ q by omega)
  have hs : stride q k + (2 * k + 1) = q := Nat.sub_add_cancel hk
  nlinarith only [h0, h1, hs]

theorem strideSum_zero (q : ℕ) : strideSum q 0 = 0 := by
  simp [strideSum]

theorem strideSum_succ (q k : ℕ) : strideSum q (k + 1) = strideSum q k + stride q k := by
  exact Finset.sum_range_succ _ _

/-- The finite decreasing-stride sum, including a possible final zero stride. -/
theorem strideSum_eq {q k : ℕ} (hk : 2 * k ≤ q + 1) :
    strideSum q k = k * (q - k) := by
  induction k with
  | zero => simp [strideSum]
  | succ k ih =>
    rw [strideSum_succ, ih (by omega)]
    exact (gap_succ (by omega)).symm

theorem gapHit_iff_strideSum (q a : ℕ) :
    GapHit q a ↔ ∃ k, 2 * k ≤ q ∧ a = strideSum q k := by
  constructor
  · rintro ⟨k, hk, ha⟩
    exact ⟨k, hk, by rw [strideSum_eq (by omega)]; exact ha⟩
  · rintro ⟨k, hk, ha⟩
    exact ⟨k, hk, by rw [strideSum_eq (by omega)] at ha; exact ha⟩

theorem gap_mono {q u v : ℕ} (huv : u ≤ v) (hv : 2 * v ≤ q) :
    u * (q - u) ≤ v * (q - v) := by
  rcases lt_or_eq_of_le huv with h | rfl
  · exact (gap_strictMono h hv).le
  · exact le_refl _

/-- Once the target lies strictly between successive sums, no later sum can hit it. -/
theorem no_gapHit_between {q a k : ℕ} (hk : 2 * (k + 1) ≤ q)
    (hlo : k * (q - k) < a) (hhi : a < (k + 1) * (q - (k + 1))) : ¬ GapHit q a := by
  rintro ⟨u, hu, ha⟩
  by_cases huk : u ≤ k
  · have hm := gap_mono huk (show 2 * k ≤ q by omega)
    omega
  · have hm := gap_mono (show k + 1 ≤ u by omega) hu
    omega

/-- Completing the square as an identity of naturals on the increasing half. -/
theorem gap_discriminant_identity {q k : ℕ} (hk : 2 * k ≤ q) :
    (q - 2 * k) ^ 2 + 4 * (k * (q - k)) = q ^ 2 := by
  have hkq : k ≤ q := by omega
  zify [hk, hkq]
  ring

/-- The discriminant margin is preserved at every residual state of the loop. -/
theorem gap_loop_margin {q a k r : ℕ} (hd : 4 * a + 16 ≤ q ^ 2)
    (hk : 2 * k ≤ q) (hr : k * (q - k) + r = a) :
    4 * r + 16 ≤ (q - 2 * k) ^ 2 := by
  have hi := gap_discriminant_identity hk
  nlinarith only [hd, hr, hi]

theorem gap_loop_gap_ge_four {q a k r : ℕ} (hd : 4 * a + 16 ≤ q ^ 2)
    (hk : 2 * k ≤ q) (hr : k * (q - k) + r = a) : 4 ≤ q - 2 * k := by
  have hm := gap_loop_margin hd hk hr
  nlinarith

/-- A root under the margin lies at least four units of doubled gap below `q`. -/
theorem gap_root_separated {q a u : ℕ} (hd : 4 * a + 16 ≤ q ^ 2)
    (hu : 2 * u ≤ q) (ha : a = u * (q - u)) : 2 * u + 4 ≤ q := by
  have hg := gap_loop_gap_ge_four (r := 0) hd hu (by omega)
  omega

theorem gap_loop_stride_ge_three {q a k r : ℕ} (hd : 4 * a + 16 ≤ q ^ 2)
    (hk : 2 * k ≤ q) (hr : k * (q - k) + r = a) : 3 ≤ stride q k := by
  have hg := gap_loop_gap_ge_four hd hk hr
  unfold stride
  omega

/-- The inner subtraction preserves both the residual equation and the half bound. -/
theorem gap_loop_step {q a k r : ℕ} (hd : 4 * a + 16 ≤ q ^ 2)
    (hk : 2 * k ≤ q) (hr : k * (q - k) + r = a) (hs : stride q k ≤ r) :
    2 * (k + 1) ≤ q ∧ (k + 1) * (q - (k + 1)) + (r - stride q k) = a := by
  have hg := gap_loop_gap_ge_four hd hk hr
  refine ⟨by omega, ?_⟩
  rw [gap_succ (by omega)]
  omega

theorem gap_loop_hit {q a k : ℕ} (hk : 2 * k ≤ q) (hr : k * (q - k) = a) :
    GapHit q a := ⟨k, hk, hr.symm⟩

theorem gap_loop_miss {q a k r : ℕ} (hd : 4 * a + 16 ≤ q ^ 2)
    (hk : 2 * k ≤ q) (hr : k * (q - k) + r = a)
    (hrpos : 0 < r) (hs : r < stride q k) : ¬ GapHit q a := by
  have hg := gap_loop_gap_ge_four hd hk hr
  apply no_gapHit_between (k := k) (by omega) (by omega)
  rw [gap_succ (by omega)]
  omega

/-- In the continue branch the residual is a strictly decreasing natural measure. -/
theorem gap_loop_residual_decreases {q a k r : ℕ} (hd : 4 * a + 16 ≤ q ^ 2)
    (hk : 2 * k ≤ q) (hr : k * (q - k) + r = a) (hs : stride q k ≤ r) :
    r - stride q k < r := by
  have hp := gap_loop_stride_ge_three hd hk hr
  omega

/-- Removing the first stride shifts the gap parameter by two. -/
theorem gap_shift {q u : ℕ} (hu : u ≤ q) :
    (u + 1) * ((q + 2) - (u + 1)) = q + 1 + u * (q - u) := by
  have hs : (q + 2) - (u + 1) = (q - u) + 1 := by omega
  calc
    _ = u * (q - u) + ((q - u) + u) + 1 := by rw [hs]; ring
    _ = _ := by rw [Nat.sub_add_cancel hu]; ring

theorem gapHit_zero (q : ℕ) : GapHit q 0 := ⟨0, by omega, by simp⟩

theorem gapHit_small {q a : ℕ} (hq : q ≤ 1) : GapHit q a ↔ a = 0 := by
  constructor
  · rintro ⟨u, hu, ha⟩
    have : u = 0 := by omega
    simpa [this] using ha
  · rintro rfl
    exact gapHit_zero q

/-- Exact hit/consume/underflow recurrence, without any discriminant assumption. -/
theorem gapHit_step (q a : ℕ) :
    GapHit (q + 2) a ↔ a = 0 ∨ (q + 1 ≤ a ∧ GapHit q (a - (q + 1))) := by
  constructor
  · rintro ⟨u, hu, ha⟩
    cases u with
    | zero => exact Or.inl (by simpa using ha)
    | succ u =>
      have hh : 2 * u ≤ q := by omega
      have he := gap_shift (show u ≤ q by omega)
      have ha' : a = q + 1 + u * (q - u) := ha.trans he
      exact Or.inr ⟨by omega, u, hh, by omega⟩
  · rintro (rfl | ⟨hs, u, hu, ha⟩)
    · exact gapHit_zero _
    · refine ⟨u + 1, by omega, ?_⟩
      rw [gap_shift (by omega)]
      omega

/-- A structurally terminating implementation of the decreasing-stride search. -/
def gapSearch : ℕ → ℕ → Bool
  | 0, a => decide (a = 0)
  | 1, a => decide (a = 0)
  | q + 2, a =>
    if a = 0 then true
    else if q + 1 ≤ a then gapSearch q (a - (q + 1))
    else false

theorem gapSearch_correct (q a : ℕ) : gapSearch q a = true ↔ GapHit q a := by
  induction q using Nat.strong_induction_on generalizing a with
  | h q ih =>
    cases q with
    | zero => rw [gapHit_small (by omega)]; simp [gapSearch]
    | succ q =>
      cases q with
      | zero => rw [gapHit_small (by omega)]; simp [gapSearch]
      | succ q =>
        rw [gapHit_step]
        by_cases ha : a = 0
        · simp [gapSearch, ha]
        · by_cases hs : q + 1 ≤ a
          · simp [gapSearch, ha, hs, ih q (by omega)]
          · simp [gapSearch, ha, hs]

theorem existsMarkovTriple_iff_gapSearch {z x : ℕ} (hz : 2 ≤ z) (hx : 1 ≤ x) :
    (∃ y, MarkovTriple x y z) ↔
      Cutoff z x ∧ gapSearch (qval z x) (aval z x) = true := by
  rw [gapSearch_correct, existsMarkovTriple_iff hz hx]

end BBRank.Markov65.Arithmetic
