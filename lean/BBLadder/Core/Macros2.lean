import BBLadder.Core.Macros

/-!
# Generic macro semantics, part 2: scans and sweeps

* `IsScan`: skip right over symbols other than `P`; on `P` do one action; on the end blank do
  another. Covers `find` (write the mark, go right), the kill-one states of `sub` (write dead),
  `zero_test.scan` and the hit-counting states.
* `IsSweepR`: walk right applying `f` to every cell, then at the end blank move left. Covers `kill`.
* `IsSweepL`: walk left applying `f`, then at the leading blank move right. Covers `unmark`.

`mapRange f l a b` applies `f` to the cells with index in `[a, b)`; it is what a sweep does to
the list, stated so that `List.count` of the result is computable.
-/

namespace Multi

variable {n k : ℕ} [Inhabited (Fin k)]

open Turing

/-! ### Trailing blanks are invisible -/

theorem tapeAt_append_default (l : List (Fin k)) (j : ℕ) (hj : j ≤ l.length) :
    tapeAt (l ++ [default]) j = tapeAt l j := by
  unfold tapeAt
  rw [List.take_append_of_le_length hj, List.drop_append_of_le_length hj]
  congr 1
  have h : BlankRel (l.drop j ++ [default]) (l.drop j) := Or.inr ⟨1, rfl⟩
  exact @Quotient.sound' _ (BlankRel.setoid (Fin k)) _ _ h

/-! ### mapRange -/

/-- Apply `f` to the cells with index in `[a, b)`. -/
def mapRange (f : Fin k → Fin k) (l : List (Fin k)) (a b : ℕ) : List (Fin k) :=
  l.take a ++ ((l.drop a).take (b - a)).map f ++ l.drop b

omit [Inhabited (Fin k)] in
theorem mapRange_self (f : Fin k → Fin k) (l : List (Fin k)) (a : ℕ) : mapRange f l a a = l := by
  simp [mapRange]

omit [Inhabited (Fin k)] in
theorem mapRange_length (f : Fin k → Fin k) (l : List (Fin k)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ l.length) :
    (mapRange f l a b).length = l.length := by
  simp [mapRange]
  omega

theorem mapRange_succ (f : Fin k → Fin k) (l : List (Fin k)) (a b : ℕ) (hab : a ≤ b) (hb : b < l.length) :
    mapRange f l a (b + 1) = (mapRange f l a b).set b (f (l.getD b default)) := by
  unfold mapRange
  have hlen1 : (l.take a).length = a := List.length_take_of_le (by omega)
  have hlen2 : (((l.drop a).take (b - a)).map f).length = b - a := by
    simp; omega
  rw [List.set_append_right _ _ (by rw [List.length_append, hlen1, hlen2]; omega)]
  rw [List.length_append, hlen1, hlen2, show b - (a + (b - a)) = 0 from by omega]
  rw [drop_eq_cons l b hb, List.set_cons_zero]
  have : (l.drop a).take (b + 1 - a) = (l.drop a).take (b - a) ++ [l.get ⟨b, hb⟩] := by
    rw [show b + 1 - a = (b - a) + 1 from by omega, List.take_succ]
    congr 1
    rw [List.getElem?_drop, show a + (b - a) = b from by omega, List.getElem?_eq_getElem hb]
    rfl
  rw [this, List.map_append, List.map_singleton, List.getD_eq_getElem l default hb]
  simp

theorem getD_set (l : List (Fin k)) (a j : ℕ) (x : Fin k) (hj : j < l.length) :
    (l.set a x).getD j default = if j = a then x else l.getD j default := by
  by_cases h : j = a
  · subst h
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hj), List.getElem_set_self, if_pos rfl]
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hj), List.getElem_set_ne (Ne.symm h),
      ← List.getD_eq_getElem _ default, if_neg h]

/-- The cells outside `[a, b)` are unchanged, those inside are mapped. -/
theorem mapRange_getD (f : Fin k → Fin k) (l : List (Fin k)) (a b j : ℕ) (hab : a ≤ b) (hb : b ≤ l.length)
    (hj : j < l.length) :
    (mapRange f l a b).getD j default = if a ≤ j ∧ j < b then f (l.getD j default) else l.getD j default := by
  induction b, hab using Nat.le_induction with
  | base => rw [mapRange_self, if_neg (by omega)]
  | succ b hab ih =>
    rw [mapRange_succ f l a b hab (by omega),
      getD_set _ _ _ _ (by rw [mapRange_length f l a b hab (by omega)]; exact hj)]
    by_cases hjb : j = b
    · subst hjb; rw [if_pos rfl, if_pos ⟨hab, by omega⟩]
    · rw [if_neg hjb, ih (by omega)]
      by_cases h1 : a ≤ j ∧ j < b
      · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
      · rw [if_neg h1, if_neg (by omega)]

/-! ### Scans -/

/-- Skip right over every symbol except `P`; on `P` write `wP` and move `dP` to `onFound`;
on the end blank write `wB` and move `dB` to `onEnd`. -/
structure IsScan (M : Machine n k) (q : Fin n) (P wP : Fin k) (dP : Dir) (onFound : Fin n)
    (wB : Fin k) (dB : Dir) (onEnd : Fin n) : Prop where
  hP : P ≠ default
  found : M q P = some (onFound, ⟨dP, wP⟩)
  blank : M q default = some (onEnd, ⟨dB, wB⟩)
  skip : ∀ s, s ≠ default → s ≠ P → M q s = some (q, ⟨Dir.right, s⟩)

/-- Skipping: with no `P` in `[i, j)` the scan moves from `i` to `j` in `j − i` steps. -/
theorem scan_skip (M : Machine n k) {q onFound onEnd : Fin n} {P wP wB : Fin k} {dP dB : Dir}
    (hq : IsScan M q P wP dP onFound wB dB onEnd) (l : List (Fin k)) (hl : IsBlock l) :
    ∀ m i, 1 ≤ i → i + m ≤ l.length → (∀ t, i ≤ t → t < i + m → l.getD t default ≠ P) →
      steps M m (some ⟨q, tapeAt l i⟩) = some ⟨q, tapeAt l (i + m)⟩ := by
  intro m
  induction m with
  | zero => intro i _ _ _; rfl
  | succ m ih =>
    intro i hi hlen hnoP
    have hlt : i < l.length := by omega
    have hs : l.getD i default ≠ default := hl.body i hi hlt
    have hnP : l.getD i default ≠ P := hnoP i (le_refl _) (by omega)
    have hstep : step M ⟨q, tapeAt l i⟩ = some ⟨q, tapeAt l (i + 1)⟩ := by
      rw [step_tapeAt M q q l i hlt (l.getD i default) Dir.right (hq.skip _ hs hnP)]
      rw [write_tapeAt l i _ hlt, set_getD_self l i default hlt, move_right_tapeAt l i hlt]
    rw [steps_succ]
    simp only [Option.some_bind, hstep]
    rw [show i + (m + 1) = (i + 1) + m from by omega]
    exact ih (i + 1) (by omega) (by omega) (fun t h1 h2 => hnoP t (by omega) (by omega))

/-- Found: on a cell holding `P` the scan writes `wP` and moves. -/
theorem scan_found (M : Machine n k) {q onFound onEnd : Fin n} {P wP wB : Fin k} {dP dB : Dir}
    (hq : IsScan M q P wP dP onFound wB dB onEnd) (l : List (Fin k)) (j : ℕ) (hj : j < l.length)
    (hP : l.getD j default = P) (hj0 : 0 < j) :
    step M ⟨q, tapeAt l j⟩ =
      some ⟨onFound, tapeAt (l.set j wP) (match dP with | Dir.right => j + 1 | Dir.left => j - 1)⟩ := by
  rw [step_tapeAt M q onFound l j hj wP dP (by rw [hP]; exact hq.found), write_tapeAt l j wP hj]
  have hlen : (l.set j wP).length = l.length := List.length_set _ _ _
  cases dP with
  | right => rw [move_right_tapeAt _ _ (by rw [hlen]; exact hj)]
  | left => rw [move_left_tapeAt _ _ hj0 (by rw [hlen]; omega)]

/-- End: on the end blank the scan writes `wB` and moves. -/
theorem scan_end (M : Machine n k) {q onFound onEnd : Fin n} {P wP wB : Fin k} {dP dB : Dir}
    (hq : IsScan M q P wP dP onFound wB dB onEnd) (l : List (Fin k)) (hl : 0 < l.length) :
    step M ⟨q, tapeAt l l.length⟩ =
      some ⟨onEnd, tapeAt (l ++ [wB]) (match dB with | Dir.right => l.length + 1 | Dir.left => l.length - 1)⟩ := by
  have hblank : l.getD l.length default = default := by simp
  have hh : (tapeAt l l.length).head = default := by rw [head_tapeAt, hblank]
  have hstep : step M ⟨q, tapeAt l l.length⟩ = some ⟨onEnd, ((tapeAt l l.length).write wB).move dB⟩ := by
    simp only [step, hh, hq.blank, Option.map_some']
  rw [hstep, write_tapeAt_end]
  have hlen : l.length < (l ++ [wB]).length := by simp
  cases dB with
  | right => rw [move_right_tapeAt _ _ hlen]
  | left => rw [move_left_tapeAt _ _ hl (by simp)]

/-! ### Sweeps -/

/-- Applying `f` at `a` and then sweeping `[a+1, b)` is sweeping `[a, b)`. -/
theorem mapRange_set_succ (f : Fin k → Fin k) (l : List (Fin k)) (a b : ℕ) (hab : a < b) (hb : b ≤ l.length) :
    mapRange f (l.set a (f (l.getD a default))) (a + 1) b = mapRange f l a b := by
  have hlen : (l.set a (f (l.getD a default))).length = l.length := List.length_set _ _ _
  apply List.ext_getElem
  · rw [mapRange_length _ _ _ _ (by omega) (by omega), mapRange_length _ _ _ _ (by omega) hb, hlen]
  · intro j h1 h2
    rw [mapRange_length _ _ _ _ (by omega) (by omega), hlen] at h1
    rw [← List.getD_eq_getElem _ default, ← List.getD_eq_getElem _ default,
      mapRange_getD _ _ _ _ _ (by omega) (by omega) (by rw [hlen]; exact h1),
      mapRange_getD _ _ _ _ _ (by omega) hb h1, getD_set l a j _ h1]
    by_cases hja : j = a
    · subst hja; simp [hab]
    · simp only [if_neg hja]
      by_cases h3 : a ≤ j ∧ j < b
      · rw [if_pos ⟨by omega, h3.2⟩, if_pos h3]
      · rw [if_neg (by omega), if_neg h3]

/-- Applying `f` at `b` and then sweeping `[a, b)` is sweeping `[a, b+1)`. -/
theorem mapRange_set_top (f : Fin k → Fin k) (l : List (Fin k)) (a b : ℕ) (hab : a ≤ b) (hb : b < l.length) :
    mapRange f (l.set b (f (l.getD b default))) a b = mapRange f l a (b + 1) := by
  have hlen : (l.set b (f (l.getD b default))).length = l.length := List.length_set _ _ _
  apply List.ext_getElem
  · rw [mapRange_length _ _ _ _ hab (by omega), mapRange_length _ _ _ _ (by omega) hb, hlen]
  · intro j h1 h2
    rw [mapRange_length _ _ _ _ hab (by omega), hlen] at h1
    rw [← List.getD_eq_getElem _ default, ← List.getD_eq_getElem _ default,
      mapRange_getD _ _ _ _ _ hab (by omega) (by rw [hlen]; exact h1),
      mapRange_getD _ _ _ _ _ (by omega) hb h1, getD_set l b j _ h1]
    by_cases hjb : j = b
    · subst hjb; simp [hab]
    · simp only [if_neg hjb]
      by_cases h3 : a ≤ j ∧ j < b
      · rw [if_pos h3, if_pos ⟨h3.1, by omega⟩]
      · rw [if_neg h3, if_neg (by omega)]

/-- `IsBlock` survives setting an interior cell to a non-blank value. -/
theorem IsBlock.set (hl : IsBlock (k := k) l) (a : ℕ) (x : Fin k) (ha : 0 < a) (hal : a < l.length)
    (hx : x ≠ default) : IsBlock (l.set a x) := by
  refine ⟨?_, ?_⟩
  · rw [getD_set l a 0 x (by omega), if_neg (by omega)]; exact hl.head
  · intro j hj0 hjl
    rw [List.length_set] at hjl
    rw [getD_set l a j x hjl]
    split_ifs with h
    · exact hx
    · exact hl.body j hj0 hjl

/-- Walk right applying `f` (which keeps cells non-blank); at the end blank move left to `nxt`. -/
structure IsSweepR (M : Machine n k) (q nxt : Fin n) (f : Fin k → Fin k) : Prop where
  blank : M q default = some (nxt, ⟨Dir.left, default⟩)
  cell : ∀ s, s ≠ default → M q s = some (q, ⟨Dir.right, f s⟩)
  keeps : ∀ s, s ≠ default → f s ≠ default

/-- Sweeping right from `i` to the end blank maps `[i, len)`. -/
theorem sweepR_run (M : Machine n k) {q nxt : Fin n} {f : Fin k → Fin k} (hq : IsSweepR M q nxt f) :
    ∀ m (l : List (Fin k)) i, IsBlock l → 1 ≤ i → i + m = l.length →
      steps M m (some ⟨q, tapeAt l i⟩) = some ⟨q, tapeAt (mapRange f l i l.length) l.length⟩ := by
  intro m
  induction m with
  | zero =>
    intro l i _ _ h
    have : i = l.length := by omega
    subst this
    rw [steps_zero, mapRange_self]
  | succ m ih =>
    intro l i hl hi hlen
    have hlt : i < l.length := by omega
    have hs : l.getD i default ≠ default := hl.body i hi hlt
    set l' := l.set i (f (l.getD i default)) with hl'
    have hl'len : l'.length = l.length := List.length_set _ _ _
    have hstep : step M ⟨q, tapeAt l i⟩ = some ⟨q, tapeAt l' (i + 1)⟩ := by
      rw [step_tapeAt M q q l i hlt (f (l.getD i default)) Dir.right (hq.cell _ hs)]
      rw [write_tapeAt l i _ hlt, move_right_tapeAt _ _ (by rw [List.length_set]; exact hlt)]
    rw [steps_succ]
    simp only [Option.some_bind, hstep]
    have hl'blk : IsBlock l' := hl.set i _ (by omega) hlt (hq.keeps _ hs)
    rw [ih l' (i + 1) hl'blk (by omega) (by rw [hl'len]; omega), hl'len, hl', mapRange_set_succ f l i _ hlt (le_refl _)]

/-- At the end blank a right sweep steps left. -/
theorem sweepR_end (M : Machine n k) {q nxt : Fin n} {f : Fin k → Fin k} (hq : IsSweepR M q nxt f)
    (l : List (Fin k)) (hl : 0 < l.length) :
    step M ⟨q, tapeAt l l.length⟩ = some ⟨nxt, tapeAt l (l.length - 1)⟩ := by
  have hblank : l.getD l.length default = default := by simp
  have hh : (tapeAt l l.length).head = default := by rw [head_tapeAt, hblank]
  have hstep : step M ⟨q, tapeAt l l.length⟩ = some ⟨nxt, ((tapeAt l l.length).write default).move Dir.left⟩ := by
    simp only [step, hh, hq.blank, Option.map_some']
  rw [hstep, write_tapeAt_end, move_left_tapeAt _ _ hl (by simp), tapeAt_append_default _ _ (by omega)]

/-- Walk left applying `f`; at the leading blank move right to `nxt`. -/
structure IsSweepL (M : Machine n k) (q nxt : Fin n) (f : Fin k → Fin k) : Prop where
  blank : M q default = some (nxt, ⟨Dir.right, default⟩)
  cell : ∀ s, s ≠ default → M q s = some (q, ⟨Dir.left, f s⟩)
  keeps : ∀ s, s ≠ default → f s ≠ default

/-- Sweeping left from `i` maps `[1, i]` and ends home in state `nxt` after `i + 1` steps. -/
theorem sweepL_run (M : Machine n k) {q nxt : Fin n} {f : Fin k → Fin k} (hq : IsSweepL M q nxt f) :
    ∀ i (l : List (Fin k)), IsBlock l → i < l.length →
      steps M (i + 1) (some ⟨q, tapeAt l i⟩) = some ⟨nxt, tapeAt (mapRange f l 1 (i + 1)) 1⟩ := by
  intro i
  induction i with
  | zero =>
    intro l hl hlen
    rw [steps_succ, steps_zero, Option.some_bind]
    have hstep : step M ⟨q, tapeAt l 0⟩ = some ⟨nxt, tapeAt l 1⟩ := by
      rw [step_tapeAt M q nxt l 0 hlen default Dir.right (by rw [hl.head]; exact hq.blank)]
      rw [write_tapeAt l 0 _ hlen, set_of_getD_eq l 0 default default hl.head hlen, move_right_tapeAt l 0 hlen]
    rw [hstep, mapRange_self]
  | succ i ih =>
    intro l hl hlen
    have hs : l.getD (i + 1) default ≠ default := hl.body (i + 1) (by omega) hlen
    set l' := l.set (i + 1) (f (l.getD (i + 1) default)) with hl'
    have hl'len : l'.length = l.length := List.length_set _ _ _
    have hstep : step M ⟨q, tapeAt l (i + 1)⟩ = some ⟨q, tapeAt l' i⟩ := by
      rw [step_tapeAt M q q l (i + 1) hlen (f (l.getD (i + 1) default)) Dir.left (hq.cell _ hs)]
      rw [write_tapeAt l (i + 1) _ hlen, move_left_tapeAt _ _ (by omega) (by rw [List.length_set]; omega),
        Nat.add_sub_cancel]
    rw [steps_succ]
    simp only [Option.some_bind, hstep]
    have hl'blk : IsBlock l' := hl.set (i + 1) _ (by omega) hlen (hq.keeps _ hs)
    rw [ih l' hl'blk (by rw [hl'len]; omega), hl', mapRange_set_top f l 1 (i + 1) (by omega) hlen]

end Multi
