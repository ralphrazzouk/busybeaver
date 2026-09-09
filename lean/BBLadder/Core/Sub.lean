import BBLadder.Core.Copy

/-!
# The `sub` macro

`sub P Q k`: for each cell of `P`, kill (turn into the dead symbol `X`) `k` cells of `Q`;
requires every `Q` cell to lie right of every `P` cell. States: `find` (scan for `P`, mark,
go to the kill chain; at the end blank go left to `uok`), `κ₀ … κ_{k-1}` (scan right for `Q`,
write `X`, move right — the last moves left to `home`; at the end blank move left to
`ufail`), `home`, `uok`/`ufail` (sweep left restoring marks, then right to `ok`/`fail`).

The result is described by `Killed d b b'`: `b'` is `b` with exactly `d` cells changed, each
from `Q` to `X`. `sub_run`: with `k · count P b ≤ count Q b` the machine reaches `ok` with
`Killed (k · count P b)`; otherwise it reaches `fail` with every `Q` killed.
-/

namespace Multi

variable {n k : ℕ} [Inhabited (Fin k)]

open Turing

/-! ### Killed -/

/-- `b'` is `b` with exactly `d` cells changed from `Q` to `X`. -/
structure Killed (Q X : Fin k) (d : ℕ) (b b' : List (Fin k)) : Prop where
  len : b'.length = b.length
  cQ : b'.count Q + d = b.count Q
  cX : b'.count X = b.count X + d
  other : ∀ s, s ≠ Q → s ≠ X → b'.count s = b.count s
  pt : ∀ i (h : i < b.length), b'[i]'(by rw [len]; exact h) ≠ b[i] → b[i] = Q ∧ b'[i]'(by rw [len]; exact h) = X

omit [Inhabited (Fin k)] in
theorem Killed.refl (Q X : Fin k) (b : List (Fin k)) : Killed Q X 0 b b :=
  ⟨rfl, by simp, by simp, fun _ _ _ => rfl, fun i h hne => absurd rfl hne⟩

omit [Inhabited (Fin k)] in
theorem Killed.trans {Q X : Fin k} {d e : ℕ} {a b c : List (Fin k)} (h1 : Killed Q X d a b) (h2 : Killed Q X e b c)
    (hQX : Q ≠ X) : Killed Q X (d + e) a c := by
  refine ⟨h2.len.trans h1.len, by have := h1.cQ; have := h2.cQ; omega, by have := h1.cX; have := h2.cX; omega,
    fun s hs1 hs2 => (h2.other s hs1 hs2).trans (h1.other s hs1 hs2), ?_⟩
  intro i h hne
  have hb : i < b.length := by rw [h1.len]; exact h
  by_cases hbc : c[i]'(by rw [h2.len]; exact hb) = b[i]
  · have hab : b[i] ≠ a[i] := by rw [← hbc]; exact hne
    obtain ⟨ha, hb'⟩ := h1.pt i h hab
    exact ⟨ha, by rw [hbc]; exact hb'⟩
  · obtain ⟨hb', hc⟩ := h2.pt i hb hbc
    refine ⟨?_, hc⟩
    by_cases hab : b[i] = a[i]
    · rw [← hab]; exact hb'
    · obtain ⟨_, hbX⟩ := h1.pt i h hab
      exact absurd (hbX.symm.trans hb') (Ne.symm hQX)

omit [Inhabited (Fin k)] in
theorem count_set_of_ne (l : List (Fin k)) (j : ℕ) (s x : Fin k) (hj : j < l.length)
    (h1 : l[j] ≠ s) (h2 : x ≠ s) : (l.set j x).count s = l.count s := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp at h1; simp [List.count_cons, h1, h2]
    | succ j => simp at hj h1; simp only [List.set_cons_succ, List.count_cons]; rw [ih j hj h1]

omit [Inhabited (Fin k)] in
theorem count_set_of_eq' (l : List (Fin k)) (j : ℕ) (x : Fin k) (hj : j < l.length)
    (hne : l[j] ≠ x) : (l.set j x).count x = l.count x + 1 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp at hne; simp [List.count_cons, hne]
    | succ j => simp at hj hne; simp only [List.set_cons_succ, List.count_cons]; rw [ih j hj hne]; omega

omit [Inhabited (Fin k)] in
/-- Killing one `Q` cell. -/
theorem Killed.set (Q X : Fin k) (hQX : Q ≠ X) (b : List (Fin k)) (q : ℕ) (hq : q < b.length) (hQ : b[q] = Q) :
    Killed Q X 1 b (b.set q X) := by
  refine ⟨List.length_set _ _ _, ?_, ?_, ?_, ?_⟩
  · have := count_set_of_eq b q Q X hq hQ (Ne.symm hQX); omega
  · exact count_set_of_eq' b q X hq (by rw [hQ]; exact hQX)
  · intro s hs1 hs2; exact count_set_of_ne b q s X hq (by rw [hQ]; exact Ne.symm hs1) (Ne.symm hs2)
  · intro i h hne
    by_cases hiq : i = q
    · subst hiq; exact ⟨hQ, List.getElem_set_self _⟩
    · exfalso; apply hne; exact List.getElem_set_ne (Ne.symm hiq) _

theorem Killed.isBlock {Q X : Fin k} {d : ℕ} {b b' : List (Fin k)} (h : Killed Q X d b b') (hb : IsBlock b)
    (hQ : Q ≠ default) (hX : X ≠ default) : IsBlock b' := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos b.length with h0 | h0
    · have : b' = [] := List.eq_nil_of_length_eq_zero (by rw [h.len, h0])
      simp [this]
    · rw [List.getD_eq_getElem _ _ (by rw [h.len]; exact h0)]
      by_cases hne : b'[0]'(by rw [h.len]; exact h0) = b[0]
      · rw [hne, ← List.getD_eq_getElem _ default]; exact hb.head
      · exfalso
        obtain ⟨hbQ, _⟩ := h.pt 0 h0 hne
        have := hb.head
        rw [List.getD_eq_getElem _ _ h0] at this
        exact hQ (this.symm.trans hbQ).symm
  · intro j hj0 hjl
    rw [h.len] at hjl
    rw [List.getD_eq_getElem _ _ (by rw [h.len]; exact hjl)]
    by_cases hne : b'[j]'(by rw [h.len]; exact hjl) = b[j]
    · rw [hne, ← List.getD_eq_getElem _ default]; exact hb.body j hj0 hjl
    · rw [(h.pt j hjl hne).2]; exact hX

omit [Inhabited (Fin k)] in
/-- Cells of a killed block that are not `X` are unchanged. -/
theorem Killed.eq_of_ne_X {Q X : Fin k} {d : ℕ} {b b' : List (Fin k)} (h : Killed Q X d b b') (i : ℕ)
    (hi : i < b.length) (hne : b'[i]'(by rw [h.len]; exact hi) ≠ X) : b'[i]'(by rw [h.len]; exact hi) = b[i] := by
  by_contra hc
  exact hne (h.pt i hi hc).2

omit [Inhabited (Fin k)] in
/-- Restoring the mark at `j` after killing from the marked block. -/
theorem Killed.set_restore {Q X P Mk : Fin k} {d : ℕ} {b b3 : List (Fin k)} (j : ℕ) (hj : j < b.length)
    (hbj : b[j] = P) (h : Killed Q X d (b.set j Mk) b3)
    (hPQ : P ≠ Q) (hPX : P ≠ X) (hMQ : Mk ≠ Q) (hMX : Mk ≠ X) (hPM : P ≠ Mk) :
    Killed Q X d b (b3.set j P) := by
  have hlen1 : (b.set j Mk).length = b.length := List.length_set _ _ _
  have hj1 : j < (b.set j Mk).length := by rw [hlen1]; exact hj
  have hj3 : j < b3.length := by rw [h.len]; exact hj1
  have hset : (b.set j Mk)[j] = Mk := List.getElem_set_self _
  have hb3j : b3[j] = Mk := by
    by_contra hc
    have := h.pt j hj1 (by rw [hset]; exact hc)
    rw [hset] at this
    exact hMQ this.1
  have hcQb : (b.set j Mk).count Q = b.count Q := count_set_of_ne b j Q Mk hj (by rw [hbj]; exact hPQ) hMQ
  have hcXb : (b.set j Mk).count X = b.count X := count_set_of_ne b j X Mk hj (by rw [hbj]; exact hPX) hMX
  have hcQ3 : (b3.set j P).count Q = b3.count Q := count_set_of_ne b3 j Q P hj3 (by rw [hb3j]; exact hMQ) hPQ
  have hcX3 : (b3.set j P).count X = b3.count X := count_set_of_ne b3 j X P hj3 (by rw [hb3j]; exact hMX) hPX
  refine ⟨by rw [List.length_set, h.len, hlen1], ?_, ?_, ?_, ?_⟩
  · rw [hcQ3, ← hcQb]; exact h.cQ
  · rw [hcX3, ← hcXb]; exact h.cX
  · intro s hsQ hsX
    have ho := h.other s hsQ hsX
    by_cases hsP : s = P
    · subst hsP
      have e1 : (b3.set j s).count s = b3.count s + 1 := count_set_of_eq' b3 j s hj3 (by rw [hb3j]; exact Ne.symm hPM)
      have e2 : (b.set j Mk).count s + 1 = b.count s := count_set_of_eq b j s Mk hj hbj (Ne.symm hPM)
      omega
    · by_cases hsM : s = Mk
      · subst hsM
        have e1 : (b3.set j P).count s + 1 = b3.count s := count_set_of_eq b3 j s P hj3 hb3j hPM
        have e2 : (b.set j s).count s = b.count s + 1 := count_set_of_eq' b j s hj (by rw [hbj]; exact hPM)
        omega
      · have e1 : (b3.set j P).count s = b3.count s := count_set_of_ne b3 j s P hj3 (by rw [hb3j]; exact Ne.symm hsM) (Ne.symm hsP)
        have e2 : (b.set j Mk).count s = b.count s := count_set_of_ne b j s Mk hj (by rw [hbj]; exact Ne.symm hsP) (Ne.symm hsM)
        omega
  · intro i hi hne
    by_cases hij : i = j
    · subst hij
      exfalso; apply hne
      rw [List.getElem_set_self _, hbj]
    · have e1 : (b3.set j P)[i]'(by rw [List.length_set, h.len, hlen1]; exact hi) = b3[i]'(by rw [h.len, hlen1]; exact hi) :=
        List.getElem_set_ne (Ne.symm hij) _
      have e2 : (b.set j Mk)[i]'(by rw [hlen1]; exact hi) = b[i] := List.getElem_set_ne (Ne.symm hij) _
      have hne' : b3[i]'(by rw [h.len, hlen1]; exact hi) ≠ (b.set j Mk)[i]'(by rw [hlen1]; exact hi) := by
        rw [e2]; rw [e1] at hne; exact hne
      have := h.pt i (by rw [hlen1]; exact hi) hne'
      rw [e2] at this
      rw [e1]
      exact this

omit [Inhabited (Fin k)] in
/-- A `P` cell of the killed block was a `P` cell before (`P ≠ X`). -/
theorem Killed.P_back {Q X P : Fin k} {d : ℕ} {b b' : List (Fin k)} (h : Killed Q X d b b') (hPX : P ≠ X)
    (i : ℕ) (hi : i < b.length) (hP : b'[i]'(by rw [h.len]; exact hi) = P) : b[i] = P := by
  rw [← h.eq_of_ne_X i hi (by rw [hP]; exact hPX)]; exact hP

omit [Inhabited (Fin k)] in
/-- Every `Q` cell of `b` lies right of every `P` cell. -/
def PleftQ (P Q : Fin k) (b : List (Fin k)) : Prop :=
  ∀ i j (hi : i < b.length) (hj : j < b.length), b[i] = P → b[j] = Q → i < j

omit [Inhabited (Fin k)] in
theorem Killed.pleftQ {Q X P : Fin k} {d : ℕ} {b b' : List (Fin k)} (h : Killed Q X d b b') (hPX : P ≠ X)
    (hQX : Q ≠ X) (hb : PleftQ P Q b) : PleftQ P Q b' := by
  intro i j hi hj hP hQ
  rw [h.len] at hi hj
  exact hb i j hi hj (h.P_back hPX i hi hP) (by rw [← h.eq_of_ne_X j hj (by rw [hQ]; exact hQX)]; exact hQ)

omit [Inhabited (Fin k)] in
theorem PleftQ.set_mark {P Q Mk : Fin k} {b : List (Fin k)} (hb : PleftQ P Q b) (j : ℕ) (hMP : Mk ≠ P) (hMQ : Mk ≠ Q) :
    PleftQ P Q (b.set j Mk) := by
  intro i i' hi hi' hP hQ
  rw [List.length_set] at hi hi'
  have hne1 : i ≠ j := by rintro rfl; rw [List.getElem_set_self _] at hP; exact hMP hP
  have hne2 : i' ≠ j := by rintro rfl; rw [List.getElem_set_self _] at hQ; exact hMQ hQ
  rw [List.getElem_set_ne (Ne.symm hne1) _] at hP
  rw [List.getElem_set_ne (Ne.symm hne2) _] at hQ
  exact hb i i' hi hi' hP hQ

omit [Inhabited (Fin k)] in
/-- With all `Q`s strictly right of index `j`, the count of `Q` after `j + 1` is the whole count. -/
theorem count_drop_of_right (Q : Fin k) (b : List (Fin k)) (j : ℕ)
    (hall : ∀ t (ht : t < b.length), b[t] = Q → j < t) : (b.drop (j + 1)).count Q = b.count Q := by
  have : b = b.take (j + 1) ++ b.drop (j + 1) := (List.take_append_drop _ _).symm
  conv_rhs => rw [this, List.count_append]
  have h0 : (b.take (j + 1)).count Q = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨t, ht, hQ⟩ := List.getElem_of_mem hmem
    have ht' : t < j + 1 := by have := ht; rw [List.length_take] at this; omega
    have htb : t < b.length := by have := ht; rw [List.length_take] at this; omega
    rw [List.getElem_take] at hQ
    have := hall t htb hQ
    omega
  omega

omit [Inhabited (Fin k)] in
theorem Killed.eq_of_ne_Q {Q X : Fin k} {d : ℕ} {b b' : List (Fin k)} (h : Killed Q X d b b') (i : ℕ)
    (hi : i < b.length) (hne : b[i] ≠ Q) : b'[i]'(by rw [h.len]; exact hi) = b[i] := by
  by_contra hc
  exact hne (h.pt i hi hc).1

/-! ### Counting Q after the first one -/

theorem count_drop_split (Q : Fin k) (b : List (Fin k)) (p q : ℕ) (hpq : p ≤ q) (hq : q < b.length)
    (hQ : b.getD q default = Q) (hno : ∀ t, p ≤ t → t < q → b.getD t default ≠ Q) :
    (b.drop p).count Q = (b.drop (q + 1)).count Q + 1 := by
  have hsplit : b.drop p = (b.drop p).take (q - p) ++ b.drop q := by
    conv_lhs => rw [← List.take_append_drop (q - p) (b.drop p)]
    rw [List.drop_drop, show p + (q - p) = q from by omega]
  rw [hsplit, List.count_append, drop_eq_cons b q hq, List.count_cons]
  have h0 : ((b.drop p).take (q - p)).count Q = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨t, ht, hQt⟩ := List.getElem_of_mem hmem
    have ht' : t < q - p := by have := ht; simp at this; omega
    rw [List.getElem_take, List.getElem_drop] at hQt
    exact hno (p + t) (by omega) (by omega) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hQt)
  rw [h0, List.getD_eq_getElem _ _ hq] at *
  simp [hQ]

/-! ### The kill chain -/

/-- From index `p` in state `κ j`, the chain `κ j … κ (kk-1)` kills the next `kk − j` cells of `Q`
(each found by scanning right) and ends in `home` inside the block; if fewer than `kk − j` remain
it kills them all and ends in `ufail` on the last block cell. -/
theorem killchain_run (M : Machine n k) (Q X : Fin k) (hQ : Q ≠ default) (hX : X ≠ default) (hQX : Q ≠ X)
    (home ufail : Fin n) (κ : ℕ → Fin n) (kk : ℕ) :
    ∀ d j, j + d = kk → 0 < d →
      (∀ i, j ≤ i → i + 1 < kk → IsScan M (κ i) Q X Dir.right (κ (i + 1)) default Dir.left ufail) →
      IsScan M (κ (kk - 1)) Q X Dir.left home default Dir.left ufail →
      ∀ (b : List (Fin k)) p, IsBlock b → 2 ≤ p → p ≤ b.length →
        (d ≤ (b.drop p).count Q →
          ∃ b' idx, Killed Q X d b b' ∧ 1 ≤ idx ∧ idx < b.length ∧
            ReachesM M ⟨κ j, tapeAt b p⟩ ⟨home, tapeAt b' idx⟩) ∧
        ((b.drop p).count Q < d →
          ∃ b', Killed Q X ((b.drop p).count Q) b b' ∧
            ReachesM M ⟨κ j, tapeAt b p⟩ ⟨ufail, tapeAt b' (b.length - 1)⟩) := by
  intro d
  induction d with
  | zero => intro j _ hd; omega
  | succ d ih =>
    intro j hjd _ hmid hlast b p hb hp hpl
    classical
    have hshape : ∃ dP onF, IsScan M (κ j) Q X dP onF default Dir.left ufail := by
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨_, _, by rw [show j = kk - 1 from by omega]; exact hlast⟩
      · exact ⟨_, _, hmid j (le_refl _) (by omega)⟩
    obtain ⟨dP, onF, hshape⟩ := hshape
    by_cases hcnt : (b.drop p).count Q = 0
    · -- no Q left: scan to the end, step left into ufail
      have hnoQ : ∀ t, p ≤ t → t < p + (b.length - p) → b.getD t default ≠ Q := by
        intro t ht1 ht2 hQt
        rw [List.count_eq_zero] at hcnt
        apply hcnt
        rw [← hQt, List.getD_eq_getElem _ _ (by omega)]
        have : b[t] = (b.drop p)[t - p]'(by simp; omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [this]
        exact List.getElem_mem _
      have h1 := scan_skip M hshape b hb (b.length - p) p (by omega) (by omega) hnoQ
      rw [show p + (b.length - p) = b.length from by omega] at h1
      have h2 := scan_end M hshape b (by omega)
      simp only [List.length_append, List.length_singleton] at h2
      rw [tapeAt_append_default b _ (by omega)] at h2
      refine ⟨fun h => by omega, fun _ => ⟨b, by rw [hcnt]; exact Killed.refl Q X b, ?_⟩⟩
      exact (ReachesM.of_steps M h1).trans M (ReachesM.of_step M h2)
    · -- there is a Q at or after p: the first one
      have hex : ∃ q, p ≤ q ∧ q < b.length ∧ b.getD q default = Q := by
        have : Q ∈ b.drop p := List.count_pos_iff.mp (by omega)
        obtain ⟨t, ht, hQt⟩ := List.getElem_of_mem this
        have ht' : t < b.length - p := by simpa using ht
        rw [List.getElem_drop] at hQt
        exact ⟨p + t, by omega, by omega, by rw [List.getD_eq_getElem _ _ (by omega)]; exact hQt⟩
      set q := Nat.find hex with hq
      have hqspec : p ≤ q ∧ q < b.length ∧ b.getD q default = Q := Nat.find_spec hex
      have hqmin : ∀ t, t < q → ¬ (p ≤ t ∧ t < b.length ∧ b.getD t default = Q) := fun t ht => Nat.find_min hex ht
      have hnoQ : ∀ t, p ≤ t → t < p + (q - p) → b.getD t default ≠ Q :=
        fun t ht1 ht2 hQt => hqmin t (by omega) ⟨ht1, by omega, hQt⟩
      set b1 := b.set q X with hb1
      have hb1len : b1.length = b.length := List.length_set _ _ _
      have hk1 : Killed Q X 1 b b1 := Killed.set Q X hQX b q hqspec.2.1 (by rw [← List.getD_eq_getElem _ default]; exact hqspec.2.2)
      have hb1blk : IsBlock b1 := hk1.isBlock hb hQ hX
      have hcsplit := count_drop_split Q b p q hqspec.1 hqspec.2.1 hqspec.2.2
        (fun t ht1 ht2 hQt => hqmin t ht2 ⟨ht1, by omega, hQt⟩)
      have hdrop1 : (b1.drop (q + 1)).count Q = (b.drop (q + 1)).count Q := by
        rw [hb1, List.drop_set_of_lt _ _ (by omega)]
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · -- last kill: move left into home
        subst hd0
        have hl : IsScan M (κ j) Q X Dir.left home default Dir.left ufail := by
          rw [show j = kk - 1 from by omega]; exact hlast
        have h1 := scan_skip M hl b hb (q - p) p (by omega) (by omega) hnoQ
        rw [show p + (q - p) = q from by omega] at h1
        have h2 := scan_found M hl b q hqspec.2.1 hqspec.2.2 (by omega)
        refine ⟨fun _ => ⟨b1, q - 1, hk1, by omega, by omega, ?_⟩, fun h => by omega⟩
        exact (ReachesM.of_steps M h1).trans M (ReachesM.of_step M h2)
      · have hm : IsScan M (κ j) Q X Dir.right (κ (j + 1)) default Dir.left ufail := hmid j (le_refl _) (by omega)
        have h1 := scan_skip M hm b hb (q - p) p (by omega) (by omega) hnoQ
        rw [show p + (q - p) = q from by omega] at h1
        have h2 := scan_found M hm b q hqspec.2.1 hqspec.2.2 (by omega)
        have ih' := ih (j + 1) (by omega) hd0 (fun i hi hi' => hmid i (by omega) hi') hlast b1 (q + 1) hb1blk
          (by omega) (by omega)
        rw [hdrop1] at ih'
        refine ⟨fun hle => ?_, fun hlt => ?_⟩
        · obtain ⟨b2, idx, hk2, hidx1, hidx2, hr⟩ := ih'.1 (by omega)
          refine ⟨b2, idx, ?_, hidx1, by rw [hb1len] at hidx2; exact hidx2, ?_⟩
          · have := hk1.trans hk2 hQX; rwa [show 1 + d = d + 1 from by omega] at this
          · exact (ReachesM.of_steps M h1).trans M ((ReachesM.of_step M h2).trans M hr)
        · obtain ⟨b2, hk2, hr⟩ := ih'.2 (by omega)
          refine ⟨b2, ?_, ?_⟩
          · have := hk1.trans hk2 hQX; rwa [show 1 + (b.drop (q + 1)).count Q = (b.drop p).count Q from by omega] at this
          · rw [hb1len] at hr
            exact (ReachesM.of_steps M h1).trans M ((ReachesM.of_step M h2).trans M hr)

/-! ### sub -/

theorem sub_run (M : Machine n k) (P Q X Mk : Fin k)
    (hP : P ≠ default) (hQ : Q ≠ default) (hX : X ≠ default) (hM : Mk ≠ default)
    (hPQ : P ≠ Q) (hPX : P ≠ X) (hPM : P ≠ Mk) (hQX : Q ≠ X) (hQM : Q ≠ Mk) (hXM : X ≠ Mk)
    (find home uok ufail ok fail : Fin n) (κ : ℕ → Fin n) (kk : ℕ) (hkk : 0 < kk)
    (hfind : IsScan M find P Mk Dir.right (κ 0) default Dir.left uok)
    (hmid : ∀ i, i + 1 < kk → IsScan M (κ i) Q X Dir.right (κ (i + 1)) default Dir.left ufail)
    (hlast : IsScan M (κ (kk - 1)) Q X Dir.left home default Dir.left ufail)
    (hhome : IsHome M home find)
    (huok : IsSweepL M uok ok (fun s => if s = Mk then P else s))
    (hufail : IsSweepL M ufail fail (fun s => if s = Mk then P else s)) :
    ∀ c (b : List (Fin k)), IsBlock b → b.count P = c → 1 < b.length → PleftQ P Q b →
      (kk * c ≤ b.count Q →
        ∃ b', Killed Q X (kk * c) b b' ∧
          ReachesM M ⟨find, tapeAt b 1⟩ ⟨ok, tapeAt (b'.map (fun s => if s = Mk then P else s)) 1⟩) ∧
      (b.count Q < kk * c →
        ∃ b', Killed Q X (b.count Q) b b' ∧
          ReachesM M ⟨find, tapeAt b 1⟩ ⟨fail, tapeAt (b'.map (fun s => if s = Mk then P else s)) 1⟩) := by
  set f : Fin k → Fin k := fun s => if s = Mk then P else s with hf
  have hf0 : f default = default := by simp [hf, Ne.symm hM]
  have hfP : f P = P := by simp [hf, hPM]
  have hfM : f Mk = P := by simp [hf]
  intro c
  induction c with
  | zero =>
    intro b hb hcount hlen _
    have hnoP : ∀ t, 1 ≤ t → t < 1 + (b.length - 1) → b.getD t default ≠ P := by
      intro t _ ht hP'
      have : P ∈ b := by
        rw [← hP', List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      rw [List.count_eq_zero] at hcount
      exact hcount this
    have h1 := scan_skip M hfind b hb (b.length - 1) 1 (le_refl _) (by omega) hnoP
    have h2 := scan_end M hfind b (by omega)
    have h3 := sweepL_run M huok (b.length - 1) b hb (by omega)
    rw [show 1 + (b.length - 1) = b.length from by omega] at h1
    simp only [List.length_append, List.length_singleton] at h2
    rw [tapeAt_append_default b _ (by omega)] at h2
    rw [show b.length - 1 + 1 = b.length from by omega, mapRange_one_eq_map f b hb.head hf0 (by omega)] at h3
    refine ⟨fun _ => ⟨b, by simpa using Killed.refl Q X b, ?_⟩, fun h => by simp at h⟩
    exact (ReachesM.of_steps M h1).trans M ((ReachesM.of_step M h2).trans M (ReachesM.of_steps M h3))
  | succ c ih =>
    intro b hb hcount hlen hord
    classical
    have hex : ∃ j, j < b.length ∧ b.getD j default = P := by
      have : P ∈ b := List.count_pos_iff.mp (by omega)
      obtain ⟨j, hj, hjP⟩ := List.getElem_of_mem this
      exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hjP⟩
    set j := Nat.find hex with hj
    have hjspec : j < b.length ∧ b.getD j default = P := Nat.find_spec hex
    have hjmin : ∀ t, t < j → ¬ (t < b.length ∧ b.getD t default = P) := fun t ht => Nat.find_min hex ht
    have hj1 : 1 ≤ j := by
      by_contra h; push_neg at h
      have h0 : j = 0 := by omega
      have := hjspec.2
      rw [h0, hb.head] at this
      exact hP this.symm
    have hbjP : b[j] = P := by rw [← List.getD_eq_getElem _ default]; exact hjspec.2
    have h1 := scan_skip M hfind b hb (j - 1) 1 (le_refl _) (by omega)
      (fun t h1 h2 hP' => hjmin t (by omega) ⟨by omega, hP'⟩)
    rw [show 1 + (j - 1) = j from by omega] at h1
    have h2 := scan_found M hfind b j hjspec.1 hjspec.2 (by omega)
    set b1 := b.set j Mk with hb1
    have hb1len : b1.length = b.length := List.length_set _ _ _
    have hb1blk : IsBlock b1 := hb.set j Mk (by omega) hjspec.1 hM
    have hord1 : PleftQ P Q b1 := hord.set_mark j (Ne.symm hPM) (Ne.symm hQM)
    have hcQ1 : b1.count Q = b.count Q := count_set_of_ne b j Q Mk hjspec.1 (by rw [hbjP]; exact hPQ) (Ne.symm hQM)
    have hb1jMk : b1[j]'(by rw [hb1len]; exact hjspec.1) = Mk := List.getElem_set_self _
    have hdrop : (b1.drop (j + 1)).count Q = b.count Q := by
      rw [← hcQ1]
      apply count_drop_of_right
      intro t ht hQt
      have hne : t ≠ j := by rintro rfl; rw [hb1jMk] at hQt; exact hQM hQt.symm
      rw [hb1len] at ht
      rw [List.getElem_set_ne (Ne.symm hne) _] at hQt
      exact hord j t hjspec.1 ht hbjP hQt
    have hchain := killchain_run M Q X hQ hX hQX home ufail κ kk kk 0 (by omega) hkk (fun i _ hi => hmid i hi) hlast
      b1 (j + 1) hb1blk (by omega) (by omega)
    rw [hdrop] at hchain
    have hcP1 : b1.count P + 1 = b.count P := count_set_of_eq b j P Mk hjspec.1 hbjP (Ne.symm hPM)
    have hpre : ReachesM M ⟨find, tapeAt b 1⟩ ⟨κ 0, tapeAt b1 (j + 1)⟩ :=
      (ReachesM.of_steps M h1).trans M (ReachesM.of_step M h2)
    by_cases hkQ : kk ≤ b.count Q
    · obtain ⟨b2, idx, hk2, hidx1, hidx2, hr⟩ := hchain.1 hkQ
      have hb2blk : IsBlock b2 := hk2.isBlock hb1blk hQ hX
      have hb2len : b2.length = b.length := hk2.len.trans hb1len
      have hhome := home_run M home find hhome b2 hb2blk idx hidx1 (by rw [hk2.len]; exact hidx2)
      have hr' : ReachesM M ⟨find, tapeAt b 1⟩ ⟨find, tapeAt b2 1⟩ :=
        (hpre.trans M hr).trans M (ReachesM.of_steps M hhome)
      have hcP2 : b2.count P = c := by
        have := hk2.other P hPQ hPX; omega
      have hcQ2 : b2.count Q + kk = b.count Q := by have := hk2.cQ; omega
      have hord2 : PleftQ P Q b2 := hk2.pleftQ hPX hQX hord1
      have hb2j : b2[j]'(by rw [hb2len]; exact hjspec.1) = Mk := by
        rw [hk2.eq_of_ne_Q j (by rw [hb1len]; exact hjspec.1) (by rw [hb1jMk]; exact hQM.symm)]
        exact hb1jMk
      have ih' := ih b2 hb2blk hcP2 (by omega) hord2
      have hmul : kk * (c + 1) = kk * c + kk := by ring
      constructor
      · intro hle
        obtain ⟨b3, hk3, hr3⟩ := ih'.1 (by omega)
        have hk13 : Killed Q X (kk + kk * c) b1 b3 := hk2.trans hk3 hQX
        have hb3j : b3[j]'(by rw [hk3.len, hb2len]; exact hjspec.1) = Mk := by
          rw [hk3.eq_of_ne_Q j (by rw [hb2len]; exact hjspec.1) (by rw [hb2j]; exact hQM.symm)]; exact hb2j
        refine ⟨b3.set j P, ?_, ?_⟩
        · have := Killed.set_restore j hjspec.1 hbjP hk13 hPQ hPX (Ne.symm hQM) (Ne.symm hXM) hPM
          rwa [show kk + kk * c = kk * (c + 1) from by ring] at this
        · refine (hr'.trans M hr3).cast M ?_
          rw [map_set_self b3 j P f (by rw [hk3.len, hb2len]; exact hjspec.1) (by rw [hb3j, hfP, hfM])]
      · intro hlt
        obtain ⟨b3, hk3, hr3⟩ := ih'.2 (by omega)
        have hk13 : Killed Q X (kk + b2.count Q) b1 b3 := hk2.trans hk3 hQX
        have hb3j : b3[j]'(by rw [hk3.len, hb2len]; exact hjspec.1) = Mk := by
          rw [hk3.eq_of_ne_Q j (by rw [hb2len]; exact hjspec.1) (by rw [hb2j]; exact hQM.symm)]; exact hb2j
        refine ⟨b3.set j P, ?_, ?_⟩
        · have := Killed.set_restore j hjspec.1 hbjP hk13 hPQ hPX (Ne.symm hQM) (Ne.symm hXM) hPM
          rwa [show kk + b2.count Q = b.count Q from by omega] at this
        · refine (hr'.trans M hr3).cast M ?_
          rw [map_set_self b3 j P f (by rw [hk3.len, hb2len]; exact hjspec.1) (by rw [hb3j, hfP, hfM])]
    · push_neg at hkQ
      obtain ⟨b2, hk2, hr⟩ := hchain.2 hkQ
      have hb2blk : IsBlock b2 := hk2.isBlock hb1blk hQ hX
      have hb2len : b2.length = b.length := hk2.len.trans hb1len
      have hsw := sweepL_run M hufail (b2.length - 1) b2 hb2blk (by omega)
      rw [show b2.length - 1 + 1 = b2.length from by omega, mapRange_one_eq_map f b2 hb2blk.head hf0 (by omega)] at hsw
      have hb2j : b2[j]'(by rw [hb2len]; exact hjspec.1) = Mk := by
        rw [hk2.eq_of_ne_Q j (by rw [hb1len]; exact hjspec.1) (by rw [hb1jMk]; exact hQM.symm)]
        exact hb1jMk
      have hmul : kk * (c + 1) = kk * c + kk := by ring
      refine ⟨fun h => by omega, fun _ => ⟨b2.set j P, ?_, ?_⟩⟩
      · exact Killed.set_restore j hjspec.1 hbjP hk2 hPQ hPX (Ne.symm hQM) (Ne.symm hXM) hPM
      · rw [hb1len] at hr
        rw [hb2len] at hsw
        refine ((hpre.trans M hr).trans M (ReachesM.of_steps M hsw)).cast M ?_
        rw [map_set_self b2 j P f (by rw [hb2len]; exact hjspec.1) (by rw [hb2j, hfP, hfM])]

end Multi
