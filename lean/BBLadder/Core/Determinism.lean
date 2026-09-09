import BBLadder.Core.Oneoff

/-!
# Two facts for the refinement argument

* `tapeAt_inj`: two blocks with the same `tapeAt _ 1` are equal (blocks have no trailing blanks,
  so the `ListBlank` quotient identifies nothing).
* `nth_cfg_eq_steps`: the machine model's `nth_cfg` is `steps` from the initial configuration, and
  halting is absorbing.
-/

namespace Multi

variable {n k : ℕ} [Inhabited (Fin k)]

open Turing

theorem blankExtends_eq_of_no_default {l₁ l₂ : List (Fin k)} (h : BlankExtends l₁ l₂)
    (h₂ : ∀ x ∈ l₂, x ≠ default) : l₁ = l₂ := by
  obtain ⟨m, rfl⟩ := h
  cases m with
  | zero => simp
  | succ m =>
    exfalso
    exact h₂ default (by simp) rfl

theorem listBlank_mk_inj {l₁ l₂ : List (Fin k)} (h : ListBlank.mk l₁ = ListBlank.mk l₂)
    (h₁ : ∀ x ∈ l₁, x ≠ default) (h₂ : ∀ x ∈ l₂, x ≠ default) : l₁ = l₂ := by
  have := @Quotient.exact' _ (BlankRel.setoid (Fin k)) _ _ h
  rcases this with h | h
  · exact blankExtends_eq_of_no_default h h₂
  · exact (blankExtends_eq_of_no_default h h₁).symm

/-- A list whose last element is not blank is determined by its `ListBlank`. -/
theorem listBlank_mk_inj_last {l₁ l₂ : List (Fin k)} (h : ListBlank.mk l₁ = ListBlank.mk l₂)
    (h₁ : l₁.getLast? ≠ some default) (h₂ : l₂.getLast? ≠ some default) : l₁ = l₂ := by
  have := @Quotient.exact' _ (BlankRel.setoid (Fin k)) _ _ h
  have key : ∀ {a b : List (Fin k)}, BlankExtends a b → b.getLast? ≠ some default → a = b := by
    intro a b ⟨m, hm⟩ hb
    cases m with
    | zero => simpa using hm.symm
    | succ m =>
      exfalso
      apply hb
      rw [hm, List.getLast?_append, List.getLast?_replicate]
      simp
  rcases this with h | h
  · exact key h h₂
  · exact (key h h₁).symm

/-- Lists of length ≥ 2 ending in a non-blank are determined by their tape with the head at
index 1. -/
theorem tapeAt_inj_last {l l' : List (Fin k)} (h0 : 1 < l.length) (h0' : 1 < l'.length)
    (hl : l.getLast? ≠ some default) (hl' : l'.getLast? ≠ some default)
    (h : tapeAt l 1 = tapeAt l' 1) : l = l' := by
  have hh0 : l.getD 0 default = l'.getD 0 default := by
    have := congrArg Tape.left h
    simp only [tapeAt, Tape.mk'] at this
    have e : ∀ (m : List (Fin k)), 1 < m.length → (m.take 1).reverse = [m.getD 0 default] := by
      intro m hm
      rcases m with _ | ⟨a, t⟩
      · simp at hm
      · simp
    rw [e l h0, e l' h0'] at this
    have := @Quotient.exact' _ (BlankRel.setoid (Fin k)) _ _ this
    rcases this with ⟨m, hm⟩ | ⟨m, hm⟩
    · cases m with
      | zero => simpa using hm.symm
      | succ m => simp at hm
    · cases m with
      | zero => simpa using hm
      | succ m => simp at hm
  have hh : l.getD 1 default = l'.getD 1 default := by
    have := congrArg Tape.head h
    rwa [head_tapeAt, head_tapeAt] at this
  have hr : ListBlank.mk (l.drop 2) = ListBlank.mk (l'.drop 2) := by
    have := congrArg Tape.right h
    simp only [tapeAt, Tape.mk', ListBlank.tail_mk] at this
    rwa [List.tail_drop, List.tail_drop] at this
  have hlast : ∀ (m : List (Fin k)), 1 < m.length → m.getLast? ≠ some default →
      (m.drop 2).getLast? ≠ some default := by
    intro m hm hne
    rcases m with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hm
    · simp at hm
    · simp only [List.drop_succ_cons, List.drop_zero]
      rcases t with _ | ⟨c, t⟩
      · simp
      · simpa using hne
  have hd := listBlank_mk_inj_last hr (hlast l h0 hl) (hlast l' h0' hl')
  have e : ∀ (m : List (Fin k)), 1 < m.length → m = m.getD 0 default :: m.getD 1 default :: m.drop 2 := by
    intro m hm
    rcases m with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hm
    · simp at hm
    · simp
  rw [e l h0, e l' h0', hh0, hh, hd]

/-- Blocks (of length ≥ 2) are determined by their tape with the head at index 1. -/
theorem tapeAt_inj {l l' : List (Fin k)} (hl : IsBlock l) (hl' : IsBlock l') (h0 : 1 < l.length)
    (h0' : 1 < l'.length) (h : tapeAt l 1 = tapeAt l' 1) : l = l' := by
  have hh : l.getD 1 default = l'.getD 1 default := by
    have := congrArg Tape.head h
    rwa [head_tapeAt, head_tapeAt] at this
  have hr : ListBlank.mk (l.drop 2) = ListBlank.mk (l'.drop 2) := by
    have := congrArg Tape.right h
    simp only [tapeAt, Tape.mk', ListBlank.tail_mk] at this
    rwa [List.tail_drop, List.tail_drop] at this
  have hnd : ∀ (m : List (Fin k)), IsBlock m → ∀ x ∈ m.drop 2, x ≠ default := by
    intro m hm x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : 2 + i < m.length := by simp at hi; omega
    rw [List.getElem_drop, ← List.getD_eq_getElem _ default]
    exact hm.body (2 + i) (by omega) hi'
  have hd := listBlank_mk_inj hr (hnd l hl) (hnd l' hl')
  have e : ∀ (m : List (Fin k)), 1 < m.length → m = m.getD 0 default :: m.getD 1 default :: m.drop 2 := by
    intro m hm
    rcases m with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hm
    · simp at hm
    · simp
  rw [e l h0, e l' h0', hl.head, hl'.head, hh, hd]

theorem nth_cfg_eq_steps (M : Machine n k) (hn : 0 < n) (i : ℕ) :
    nth_cfg M hn i = steps M i (some (init hn)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [steps_succ]
    -- steps (i+1) c = steps i (c.bind step); relate to nth_cfg's recursion
    have : ∀ j (c : Option (Cfg n k)), steps M j (c.bind (step M)) = (steps M j c).bind (step M) := by
      intro j
      induction j with
      | zero => intro c; rfl
      | succ j ihj => intro c; rw [steps_succ, steps_succ, ihj]
    rw [this, ← ih]
    cases h : nth_cfg M hn i <;> simp [nth_cfg, h]

theorem steps_none_absorb (M : Machine n k) (m : ℕ) : steps M m none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [steps_succ]; simpa using ih

theorem steps_mono_none (M : Machine n k) {a b : ℕ} (hab : a ≤ b) (c : Option (Cfg n k))
    (h : steps M a c = none) : steps M b c = none := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + a := ⟨b - a, by omega⟩
  rw [steps_add, h, steps_none_absorb]

end Multi
