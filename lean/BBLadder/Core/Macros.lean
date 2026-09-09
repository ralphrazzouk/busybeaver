import BBLadder.Core.Tape

/-!
# Generic macro semantics

Each `bb.asm` macro is a small family of states with fixed row shapes. Here the
shapes are defined as predicates on a machine (`IsHome`, `IsSkipR`, `IsSweepL`)
and their behaviour on block tapes is proved once, by induction on the head
index. For a concrete generated machine the predicate is decided by
`native_decide`, so instantiating a macro lemma on state `q` costs one line.
-/

namespace Multi

variable {n k : ℕ} [Inhabited (Fin k)]

/-- `m` steps of the machine on an optional configuration. -/
def steps (M : Machine n k) (m : ℕ) (c : Option (Cfg n k)) : Option (Cfg n k) :=
  Nat.iterate (fun o => o.bind (step M)) m c

theorem steps_zero (M : Machine n k) (c) : steps M 0 c = c := rfl

theorem steps_succ (M : Machine n k) (m : ℕ) (c) :
    steps M (m + 1) c = steps M m (c.bind (step M)) := by
  unfold steps; rw [Function.iterate_succ_apply]

theorem steps_add (M : Machine n k) (a b : ℕ) (c) :
    steps M (a + b) c = steps M a (steps M b c) := by
  unfold steps; rw [Function.iterate_add_apply]

omit [Inhabited (Fin k)] in
theorem set_getD_self (l : List (Fin k)) (i : ℕ) (d : Fin k) (h : i < l.length) :
    l.set i (l.getD i d) = l := by
  induction l generalizing i with
  | nil => simp at h
  | cons b t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp at h
      have := ih i h
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      simpa using this

omit [Inhabited (Fin k)] in
theorem set_of_getD_eq (l : List (Fin k)) (i : ℕ) (d a : Fin k) (h : l.getD i d = a) (hi : i < l.length) :
    l.set i a = l := by
  subst h; exact set_getD_self l i d hi

/-- A block tape: the leading cell is blank and the block cells are not. -/
structure IsBlock (l : List (Fin k)) : Prop where
  head : l.getD 0 default = default
  body : ∀ j, 0 < j → j < l.length → l.getD j default ≠ default

/-- `home` state: on blank move right to `nxt`; on any other symbol move left and stay. -/
def IsHome (M : Machine n k) (q nxt : Fin n) : Prop :=
  M q default = some (nxt, ⟨Turing.Dir.right, default⟩) ∧
  ∀ s, s ≠ default → M q s = some (q, ⟨Turing.Dir.left, s⟩)

/-- From any block index `1 ≤ i < l.length`, a `home` state reaches index 1 in state `nxt`
after `i + 1` steps, leaving the tape unchanged. -/
theorem home_run (M : Machine n k) (q nxt : Fin n) (hq : IsHome M q nxt) (l : List (Fin k))
    (hl : IsBlock l) :
    ∀ i, 1 ≤ i → i < l.length →
      steps M (i + 1) (some ⟨q, tapeAt l i⟩) = some ⟨nxt, tapeAt l 1⟩ := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · -- index 1: one step left onto the blank, one step right to nxt
      rw [steps_succ, steps_succ, steps_zero]
      have h1 : step M ⟨q, tapeAt l 1⟩ = some ⟨q, tapeAt l 0⟩ := by
        rw [step_tapeAt M q q l 1 hi (l.getD 1 default) Turing.Dir.left (hq.2 _ (hl.body 1 (by omega) hi))]
        rw [write_tapeAt l 1 _ hi, set_getD_self l 1 default hi, move_left_tapeAt l 1 (by omega) (by omega)]
      have h2 : step M ⟨q, tapeAt l 0⟩ = some ⟨nxt, tapeAt l 1⟩ := by
        have hl0 : 0 < l.length := by omega
        rw [step_tapeAt M q nxt l 0 hl0 default Turing.Dir.right (by rw [hl.head]; exact hq.1)]
        rw [write_tapeAt l 0 _ hl0, set_of_getD_eq l 0 default default hl.head hl0,
          move_right_tapeAt l 0 hl0]
      simp only [Option.some_bind, Nat.zero_add, h1, h2]
    · -- index i + 1 ≥ 2: step left, then the induction hypothesis
      have hstep : step M ⟨q, tapeAt l (i + 1)⟩ = some ⟨q, tapeAt l i⟩ := by
        rw [step_tapeAt M q q l (i + 1) hi (l.getD (i + 1) default) Turing.Dir.left
          (hq.2 _ (hl.body (i + 1) (by omega) hi))]
        rw [write_tapeAt l (i + 1) _ hi, set_getD_self l (i + 1) default hi,
          move_left_tapeAt l (i + 1) (by omega) (by omega)]
        simp
      rw [steps_succ]
      simp only [Option.some_bind, hstep]
      exact ih hpos (by omega)

/-- "Skip right" state: on blank do `act` (write `a`, move `d`, go to `nxt`); on any other
symbol move right and stay. -/
def IsSkipR (M : Machine n k) (q nxt : Fin n) (a : Fin k) (d : Turing.Dir) : Prop :=
  M q default = some (nxt, ⟨d, a⟩) ∧
  ∀ s, s ≠ default → M q s = some (q, ⟨Turing.Dir.right, s⟩)

/-- From index `1 ≤ i ≤ l.length` a skip-right state reaches the end blank unchanged. -/
theorem skipR_run (M : Machine n k) (q nxt : Fin n) (a : Fin k) (d : Turing.Dir)
    (hq : IsSkipR M q nxt a d) (l : List (Fin k)) (hl : IsBlock l) :
    ∀ m i, i + m = l.length → 1 ≤ i →
      steps M m (some ⟨q, tapeAt l i⟩) = some ⟨q, tapeAt l l.length⟩ := by
  intro m
  induction m with
  | zero =>
    intro i h _
    have : i = l.length := by omega
    subst this; rfl
  | succ m ih =>
    intro i h hi
    have hlt : i < l.length := by omega
    have hstep : step M ⟨q, tapeAt l i⟩ = some ⟨q, tapeAt l (i + 1)⟩ := by
      rw [step_tapeAt M q q l i hlt (l.getD i default) Turing.Dir.right (hq.2 _ (hl.body i hi hlt))]
      rw [write_tapeAt l i _ hlt, set_getD_self l i default hlt, move_right_tapeAt l i hlt]
    rw [steps_succ]
    simp only [Option.some_bind, hstep]
    exact ih (i + 1) (by omega) (by omega)

/-- At the end blank, a skip-right state performs its action: writes `a` (extending the
block) and moves. Right move lands on the new end blank; left move lands on the new cell. -/
theorem skipR_act (M : Machine n k) (q nxt : Fin n) (a : Fin k) (d : Turing.Dir)
    (hq : IsSkipR M q nxt a d) (l : List (Fin k)) (hl : 0 < l.length) :
    step M ⟨q, tapeAt l l.length⟩ =
      some ⟨nxt, tapeAt (l ++ [a]) (match d with | Turing.Dir.right => l.length + 1 | Turing.Dir.left => l.length - 1)⟩ := by
  have hblank : l.getD l.length default = default := by simp
  have hlen : l.length < (l ++ [a]).length := by simp
  have hstep : step M ⟨q, tapeAt l l.length⟩ = some ⟨nxt, ((tapeAt l l.length).write a).move d⟩ := by
    have hh : (tapeAt l l.length).head = default := by rw [head_tapeAt, hblank]
    simp only [step, hh, hq.1, Option.map_some']
  rw [hstep, write_tapeAt_end]
  cases d with
  | right => rw [move_right_tapeAt _ _ hlen]
  | left => rw [move_left_tapeAt _ _ hl (by simp)]

end Multi
