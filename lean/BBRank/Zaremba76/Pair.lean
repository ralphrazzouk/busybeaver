import BBRank.Zaremba76.Cleanup

/-! One candidate pair `(a, b)`: the alternating left/right division phases on the two work blocks, from the first `Lmark` entry to the accept (`InitQ0` on the merged input) or reject (`NextEraseA` on the last `a` cell) configuration. The machine-level outcome is characterised by `phaseOk`, a quota-bounded subtractive Euclid recursion, which is then shown equivalent to the ordinary Euclidean-quotient statement `EuclidOk`. Every block length, gap, and quota is symbolic. -/
namespace BBRank.Zaremba76
open Turing Multi
open M76 (machine)

/-! ### The abstract phase recursion -/

/-- `phaseOk p q k`: the current dividend block `p`, divisor block `q`, and remaining quota `k` lead to acceptance. A full traversal (`p > q`) spends one quota cell and needs at least two; a split with `p = q` accepts exactly when the surviving block has length one; a split with `p < q` swaps roles, continues on `(q - p, p)`, and refreshes the quota to `5`. Both blocks must be nonempty. -/
def phaseOk (p q k : ℕ) : Prop :=
  if _h : 0 < p ∧ 0 < q then
    if p = q then p = 1
    else if p < q then phaseOk (q - p) p 5
    else 2 ≤ k ∧ phaseOk (p - q) q (k - 1)
  else False
termination_by p + q
decreasing_by all_goals (simp_wf; omega)

theorem phaseOk_eq {p q k : ℕ} (hp : 0 < p) (h : p = q) : phaseOk p q k ↔ p = 1 := by
  rw [phaseOk, dif_pos ⟨hp, h ▸ hp⟩, if_pos h]

theorem phaseOk_lt {p q k : ℕ} (hp : 0 < p) (h : p < q) : phaseOk p q k ↔ phaseOk (q - p) p 5 := by
  rw [phaseOk, dif_pos ⟨hp, lt_trans hp h⟩, if_neg (Nat.ne_of_lt h), if_pos h]

theorem phaseOk_gt {p q k : ℕ} (hq : 0 < q) (h : q < p) :
    phaseOk p q k ↔ 2 ≤ k ∧ phaseOk (p - q) q (k - 1) := by
  rw [phaseOk, dif_pos ⟨lt_trans hq h, hq⟩, if_neg (Nat.ne_of_gt h), if_neg (Nat.lt_asymm h)]

/-! ### Euclidean quotients -/

/-- `EuclidOk d b` (for `b ≥ 1`): running the Euclidean algorithm on `(d, b)`, every non-final quotient is at most `5`, the final quotient is at most `6`, and the final divisor is `1`. -/
def EuclidOk (d b : ℕ) : Prop :=
  if _h : 0 < b then
    if d % b = 0 then b = 1 ∧ d / b ≤ 6 else d / b ≤ 5 ∧ EuclidOk b (d % b)
  else False
termination_by b
decreasing_by all_goals (simp_wf; exact Nat.mod_lt _ _h)

theorem euclidOk_unfold {d b : ℕ} (hb : 0 < b) :
    EuclidOk d b ↔ (if d % b = 0 then b = 1 ∧ d / b ≤ 6 else d / b ≤ 5 ∧ EuclidOk b (d % b)) := by
  rw [EuclidOk, dif_pos hb]

/-- Intermediate form: `p` is what remains of the dividend after one free subtraction of `q`, and `k` is the remaining quota. -/
def Aux (p q k : ℕ) : Prop :=
  if p % q = 0 then q = 1 ∧ p / q ≤ k else p / q < k ∧ EuclidOk q (p % q)

theorem sub_mod_eq {p q : ℕ} (h : q ≤ p) : (p - q) % q = p % q := by
  have := Nat.add_mod_right (p - q) q
  rw [Nat.sub_add_cancel h] at this
  exact this.symm

theorem sub_div_eq {p q : ℕ} (hq : 0 < q) (h : q ≤ p) : p / q = (p - q) / q + 1 := by
  have := Nat.add_div_right (p - q) hq
  rwa [Nat.sub_add_cancel h] at this

theorem aux_eq {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) : Aux p p k ↔ p = 1 := by
  unfold Aux
  rw [Nat.mod_self, Nat.div_self hp, if_pos rfl]
  exact ⟨fun h => h.1, fun h => ⟨h, hk⟩⟩

theorem aux_lt {p q k : ℕ} (hp : 0 < p) (h : p < q) (hk : 1 ≤ k) : Aux p q k ↔ EuclidOk q p := by
  unfold Aux
  rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, if_neg (by omega)]
  exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

theorem aux_gt {p q k : ℕ} (hq : 0 < q) (h : q < p) (hk : 1 ≤ k) :
    Aux p q k ↔ Aux (p - q) q (k - 1) := by
  unfold Aux
  rw [sub_div_eq hq h.le, sub_mod_eq h.le]
  generalize (p - q) / q = t
  by_cases h0 : p % q = 0
  · rw [if_pos h0, if_pos h0]
    exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  · rw [if_neg h0, if_neg h0]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

theorem not_aux_zero {p q : ℕ} (hq : 0 < q) (h : q < p) : ¬ Aux (p - q) q 0 := by
  unfold Aux
  rw [sub_mod_eq h.le]
  by_cases h0 : p % q = 0
  · rw [if_pos h0]
    rintro ⟨rfl, h1⟩
    rw [Nat.div_one] at h1
    omega
  · rw [if_neg h0]
    rintro ⟨h1, _⟩
    exact Nat.not_lt_zero _ h1

/-- One Euclidean step `d = q·b + r` in the intermediate form: the first subtraction is free and the remaining quota is `5`. -/
theorem euclidOk_iff_aux {d b : ℕ} (hb : 0 < b) (hbd : b < d) : EuclidOk d b ↔ Aux (d - b) b 5 := by
  rw [euclidOk_unfold hb]
  unfold Aux
  rw [sub_mod_eq hbd.le, sub_div_eq hb hbd.le]
  generalize (d - b) / b = t
  by_cases h0 : d % b = 0
  · rw [if_pos h0, if_pos h0]
    exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
  · rw [if_neg h0, if_neg h0]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

/-- The phase recursion agrees with the quotient form on all positive inputs with positive quota. -/
theorem phaseOk_iff_aux (n : ℕ) : ∀ p q k, p + q ≤ n → 0 < p → 0 < q → 1 ≤ k →
    (phaseOk p q k ↔ Aux p q k) := by
  induction n with
  | zero => intro p q k hn hp; omega
  | succ n ih =>
    intro p q k hn hp hq hk
    rcases Nat.lt_trichotomy p q with hlt | heq | hgt
    · rw [phaseOk_lt hp hlt, aux_lt hp hlt hk, ih (q - p) p 5 (by omega) (by omega) hp (by omega),
        euclidOk_iff_aux hp hlt]
    · subst heq
      rw [phaseOk_eq hp rfl, aux_eq hp hk]
    · rw [phaseOk_gt hq hgt, aux_gt hq hgt hk]
      rcases Nat.lt_or_ge k 2 with hk1 | hk2
      · have : k = 1 := by omega
        subst this
        exact ⟨fun h => absurd h.1 (by decide), fun h => absurd h (not_aux_zero hq hgt)⟩
      · rw [ih (p - q) q (k - 1) (by omega) (by omega) hq (by omega)]
        exact ⟨fun h => h.2, fun h => ⟨hk2, h⟩⟩

/-- Candidate pair `(d, b)`: the machine copies the blocks `d - b` and `b` and starts a left phase with quota `5`. -/
def Ok (d b : ℕ) : Prop := phaseOk (d - b) b 5

/-- The machine criterion is the Euclidean-quotient criterion. -/
theorem ok_iff_euclidOk {d b : ℕ} (hb : 1 ≤ b) (hbd : b < d) : Ok d b ↔ EuclidOk d b := by
  unfold Ok
  rw [phaseOk_iff_aux _ (d - b) b 5 le_rfl (by omega) hb (by omega), euclidOk_iff_aux hb hbd]

/-! ### Endpoints and the decision predicate -/

/-- Accept: `InitQ0` on the second quota cell with the merged input `1^d 0 1`, blank beyond. -/
def acceptCfg (d : ℕ) : Multi.Cfg 76 2 := cfg 44 (0 :: (ones 1 ++ 0 :: ones d)) []
/-- Reject: `NextEraseA` on the last `a` cell with the separator filled, blank beyond. -/
def rejectCfg (a b : ℕ) : Multi.Cfg 76 2 := lcfg 8 (ones a) (ones (b + 1))

theorem accept_pad (d n : ℕ) : cfg 44 (0 :: (ones 1 ++ 0 :: ones d)) (zeros n) = acceptCfg d :=
  cfg_pad_right 44 _ [] n

theorem reject_pad (a b n : ℕ) : lcfg 8 (ones a) (ones (b + 1) ++ zeros n) = rejectCfg a b :=
  lcfg_pad_right 8 (ones a) (ones (b + 1)) n

/-- `c` reaches `acc` when `ok` holds and `rej` otherwise. -/
def Decides (c : Multi.Cfg 76 2) (ok : Prop) (acc rej : Multi.Cfg 76 2) : Prop :=
  (ok → Goes c acc) ∧ (¬ ok → Goes c rej)

theorem Decides.of_goes {c c' acc rej : Multi.Cfg 76 2} {ok : Prop} (h : Goes c c')
    (hd : Decides c' ok acc rej) : Decides c ok acc rej :=
  ⟨fun ho => h.trans machine (hd.1 ho), fun ho => h.trans machine (hd.2 ho)⟩

theorem Decides.congr {c acc rej : Multi.Cfg 76 2} {ok ok' : Prop} (h : ok ↔ ok')
    (hd : Decides c ok acc rej) : Decides c ok' acc rej :=
  ⟨fun ho => hd.1 (h.mpr ho), fun ho => hd.2 (fun h' => ho (h.mp h'))⟩

theorem Decides.accept {c acc rej : Multi.Cfg 76 2} {ok : Prop} (hok : ok) (h : Goes c acc) :
    Decides c ok acc rej :=
  ⟨fun _ => h, fun hn => absurd hok hn⟩

theorem Decides.reject {c acc rej : Multi.Cfg 76 2} {ok : Prop} (hok : ¬ ok) (h : Goes c rej) :
    Decides c ok acc rej :=
  ⟨fun ho => absurd ho hok, fun _ => h⟩

/-! ### Kernel lemmas in arithmetic form, on the genuinely blank right tail -/

/-- Left full traversal: `(k, m, x, y) ↦ (k - 1, m + y + 1, x - y, y)`. -/
theorem lfull (a b k m x y : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hy : 1 ≤ y) (hxy : y < x) :
    Goes (Lcfg a b k m x y) (Lcfg a b (k - 1) (m + y + 1) (x - y) y) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = d + y' + 2 := ⟨x - y' - 2, by omega⟩
  have h := left_full a b k' m' d y' (zeros 0)
  rw [LcfgR_zeros, LcfgR_zeros] at h
  rw [show k' + 2 - 1 = k' + 1 by omega, show m' + 1 + (y' + 1) + 1 = m' + y' + 3 by omega,
    show d + y' + 2 - (y' + 1) = d + 1 by omega]
  exact h

/-- Left full traversal on the last quota cell: reject. -/
theorem lfail (a b m x y : ℕ) (hm : 1 ≤ m) (hy : 1 ≤ y) (hxy : y < x) :
    Goes (Lcfg a b 1 m x y) (rejectCfg a b) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = d + y' + 2 := ⟨x - y' - 2, by omega⟩
  have h1 := left_full_fail a b m' d y' (zeros 0)
  rw [LcfgR_zeros] at h1
  have h2 := quota_fail a b (m' + y' + 1) d y' (zeros 0)
  rw [zeros_append', reject_pad] at h2
  exact h1.trans machine h2

/-- Left split with `x = y = 1`: accept. -/
theorem lterm_success (a b k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Goes (Lcfg (a + 1) b k m 1 1) (acceptCfg (b + a + 1)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 := left_split (a + 1) b (k' + 1) m' 0 0 (zeros 0)
  rw [LcfgR_zeros] at h1
  have h2 := lterminal_success a b k' (m' + 1) (zeros 0)
  simp only [zeros_append, zeros_append', Nat.add_zero, Nat.zero_add] at h1 h2
  rw [accept_pad] at h2
  exact h1.trans machine h2

/-- Left split with `x = y ≥ 2`: reject. -/
theorem lterm_fail (a b k m x : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hx : 2 ≤ x) :
    Goes (Lcfg a b k m x x) (rejectCfg a b) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, x = r + 2 := ⟨x - 2, by omega⟩
  have h1 := left_split a b (k' + 1) m' (r + 1) 0 (zeros 0)
  rw [LcfgR_zeros] at h1
  have h2 := lterminal_fail a b k' (m' + r + 2) r (zeros 0)
  simp only [zeros_append, zeros_append', Nat.add_zero, Nat.zero_add] at h1 h2
  rw [reject_pad] at h2
  exact h1.trans machine h2

/-- Left split with `x < y`: reset into a right phase on `(x, y - x)` with quota `5` and gap `k + m + x - 5`. -/
theorem lsplit_reset (a b k m x y : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : 6 ≤ k + m) (hx : 1 ≤ x)
    (hxy : x < y) : Goes (Lcfg a b k m x y) (Rcfg a b 5 (k + m + x - 5) x (y - x)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, x = r + 1 := ⟨x - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, y = r + (s + 1) + 1 := ⟨y - r - 2, by omega⟩
  have h1 := left_split a b (k' + 1) m' r (s + 1) (zeros 0)
  rw [LcfgR_zeros] at h1
  have h2 := reset_left a b k' (m' + r + 1) (k' + m' + r - 3) r s (zeros 0) (by omega)
  rw [RcfgR_zeros] at h2
  rw [show k' + 1 + (m' + 1) + (r + 1) - 5 = k' + m' + r - 3 + 1 by omega,
    show r + (s + 1) + 1 - (r + 1) = s + 1 by omega]
  exact h1.trans machine h2

/-- Right full traversal: `(k, m, x, y) ↦ (k - 1, m + 1, x, y - x)`. -/
theorem rfull (a b k m x y : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hx : 1 ≤ x) (hxy : x < y) :
    Goes (Rcfg a b k m x y) (Rcfg a b (k - 1) (m + 1) x (y - x)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = j + t + 2 := ⟨y - j - 2, by omega⟩
  have h := right_full a b k' m' j t (zeros 0)
  rw [zeros_append', RcfgR_zeros, RcfgR_zeros] at h
  rw [show k' + 2 - 1 = k' + 1 by omega, show j + t + 2 - (j + 1) = t + 1 by omega]
  exact h

/-- Right full traversal on the last quota cell: reject. -/
theorem rfail (a b m x y : ℕ) (hm : 1 ≤ m) (hx : 1 ≤ x) (hxy : x < y) :
    Goes (Rcfg a b 1 m x y) (rejectCfg a b) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = j + t + 2 := ⟨y - j - 2, by omega⟩
  have h1 := right_full_fail a b m' j t (zeros 0)
  rw [RcfgR_zeros] at h1
  have h2 := quota_fail a b m' j t (zeros (j + 1) ++ zeros 0)
  simp only [zeros_append, zeros_append', Nat.add_zero, Nat.zero_add] at h1 h2
  rw [reject_pad] at h2
  exact h1.trans machine h2

/-- Right split with `x = y = 1`: accept. -/
theorem rterm_success (a b k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Goes (Rcfg (a + 1) b k m 1 1) (acceptCfg (b + a + 1)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 := right_split (a + 1) b (k' + 1) m' 0 0 (zeros 0)
  rw [RcfgR_zeros] at h1
  have h2 := rterminal_success a b k' m' (zeros (0 + 1) ++ zeros 0)
  simp only [zeros_append, zeros_append', Nat.add_zero, Nat.zero_add] at h1 h2
  rw [accept_pad] at h2
  exact h1.trans machine h2

/-- Right split with `x = y ≥ 2`: reject. -/
theorem rterm_fail (a b k m y : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hy : 2 ≤ y) :
    Goes (Rcfg a b k m y y) (rejectCfg a b) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, y = r + 2 := ⟨y - 2, by omega⟩
  have h1 := right_split a b (k' + 1) m' 0 (r + 1) (zeros 0)
  rw [RcfgR_zeros] at h1
  have h2 := rterminal_fail a b k' m' r (zeros (r + 1 + 1) ++ zeros 0)
  simp only [zeros_append, zeros_append', Nat.add_zero, Nat.zero_add] at h1 h2
  rw [reject_pad] at h2
  exact h1.trans machine h2

/-- Right split with `y < x`: reset into a left phase on `(x - y, y)` with quota `5` and gap `k + m - 5`. -/
theorem rsplit_reset (a b k m x y : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : 6 ≤ k + m) (hy : 1 ≤ y)
    (hxy : y < x) : Goes (Rcfg a b k m x y) (Lcfg a b 5 (k + m - 5) (x - y) y) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = t + 1 := ⟨y - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 + t + 1 := ⟨x - t - 2, by omega⟩
  have h1 := right_split a b (k' + 1) m' (j + 1) t (zeros 0)
  rw [RcfgR_zeros] at h1
  have h2 := reset_right a b k' m' (k' + m' - 4) j (t + 1) (zeros (t + 1) ++ zeros 0) (by omega)
  simp only [zeros_append', Nat.add_zero] at h1 h2
  rw [LcfgR_zeros] at h2
  rw [show k' + 1 + (m' + 1) - 5 = k' + m' - 4 + 1 by omega,
    show j + 1 + t + 1 - (t + 1) = j + 1 by omega]
  exact h1.trans machine h2

/-! ### The phase decision -/

/-- Every left phase decides `phaseOk x y k` and every right phase decides `phaseOk y x k`, provided the quota and gap are positive with `k + m ≥ 6` and both work blocks are nonempty. Strong induction on the total work `x + y`. -/
theorem phase_decides (n : ℕ) : ∀ (a b k m x y : ℕ), x + y ≤ n → 1 ≤ k → 1 ≤ m → 6 ≤ k + m →
    1 ≤ x → 1 ≤ y →
    Decides (Lcfg (a + 1) b k m x y) (phaseOk x y k) (acceptCfg (b + a + 1)) (rejectCfg (a + 1) b) ∧
    Decides (Rcfg (a + 1) b k m x y) (phaseOk y x k) (acceptCfg (b + a + 1)) (rejectCfg (a + 1) b) := by
  induction n with
  | zero => intro a b k m x y hn _ _ _ hx; omega
  | succ n ih =>
    intro a b k m x y hn hk hm hkm hx hy
    constructor
    · rcases Nat.lt_trichotomy x y with hlt | heq | hgt
      · have h := lsplit_reset (a + 1) b k m x y hk hm hkm hx hlt
        have ihr := (ih a b 5 (k + m + x - 5) x (y - x) (by omega) (by omega) (by omega) (by omega)
          hx (by omega)).2
        exact Decides.congr (phaseOk_lt hx hlt).symm (Decides.of_goes h ihr)
      · subst heq
        by_cases h1 : x = 1
        · subst h1
          exact Decides.accept ((phaseOk_eq hx rfl).mpr rfl) (lterm_success a b k m hk hm)
        · exact Decides.reject (fun h => h1 ((phaseOk_eq hx rfl).mp h))
            (lterm_fail (a + 1) b k m x hk hm (by omega))
      · rcases Nat.lt_or_ge k 2 with hk1 | hk2
        · have : k = 1 := by omega
          subst this
          refine Decides.reject ?_ (lfail (a + 1) b m x y hm hy hgt)
          rw [phaseOk_gt hy hgt]
          exact fun h => absurd h.1 (by decide)
        · have h := lfull (a + 1) b k m x y hk2 hm hy hgt
          have ihl := (ih a b (k - 1) (m + y + 1) (x - y) y (by omega) (by omega) (by omega)
            (by omega) (by omega) hy).1
          refine Decides.congr ?_ (Decides.of_goes h ihl)
          rw [phaseOk_gt hy hgt]
          exact ⟨fun h => ⟨hk2, h⟩, fun h => h.2⟩
    · rcases Nat.lt_trichotomy y x with hlt | heq | hgt
      · have h := rsplit_reset (a + 1) b k m x y hk hm hkm hy hlt
        have ihl := (ih a b 5 (k + m - 5) (x - y) y (by omega) (by omega) (by omega) (by omega)
          (by omega) hy).1
        exact Decides.congr (phaseOk_lt hy hlt).symm (Decides.of_goes h ihl)
      · subst heq
        by_cases h1 : y = 1
        · subst h1
          exact Decides.accept ((phaseOk_eq hy rfl).mpr rfl) (rterm_success a b k m hk hm)
        · exact Decides.reject (fun h => h1 ((phaseOk_eq hy rfl).mp h))
            (rterm_fail (a + 1) b k m y hk hm (by omega))
      · rcases Nat.lt_or_ge k 2 with hk1 | hk2
        · have : k = 1 := by omega
          subst this
          refine Decides.reject ?_ (rfail (a + 1) b m x y hm hx hgt)
          rw [phaseOk_gt hx hgt]
          exact fun h => absurd h.1 (by decide)
        · have h := rfull (a + 1) b k m x y hk2 hm hx hgt
          have ihr := (ih a b (k - 1) (m + 1) x (y - x) (by omega) (by omega) (by omega)
            (by omega) hx (by omega)).2
          refine Decides.congr ?_ (Decides.of_goes h ihr)
          rw [phaseOk_gt hx hgt]
          exact ⟨fun h => ⟨hk2, h⟩, fun h => h.2⟩

end BBRank.Zaremba76
