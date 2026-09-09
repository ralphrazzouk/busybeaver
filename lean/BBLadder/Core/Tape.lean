import BBLadder.Core.Multi

/-!
# Block tapes

The assembled machines (`bb.asm`) keep one contiguous block of non-blank cells
starting at cell 0. We represent the tape by the list `l = blank :: block` and a
head index `i` into it: `i = 0` is the blank left of the block, `i = 1` is cell 0
("home"), `i = l.length` is the blank right of the block. The machine never
moves left from index 0 or right from index `l.length`, so this covers every
configuration that arises.

`tapeAt l i` is the corresponding `Turing.Tape`; the lemmas below turn `move`
and `write` on it into `List` operations, so macro semantics can be proved by
induction on lists and then instantiated on the generated machine.
-/

namespace Multi

variable {k : ℕ} [Inhabited (Fin k)]

open Turing

/-- The tape whose cells are `l` (with `l.head` the blank left of the block), head at index `i`. -/
def tapeAt (l : List (Fin k)) (i : ℕ) : Tape (Fin k) :=
  Tape.mk' (ListBlank.mk (l.take i).reverse) (ListBlank.mk (l.drop i))

omit [Inhabited (Fin k)] in
theorem take_set (l : List (Fin k)) (i : ℕ) (a : Fin k) : (l.set i a).take i = l.take i := by
  induction l generalizing i with
  | nil => simp
  | cons b t ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

omit [Inhabited (Fin k)] in
theorem drop_set (l : List (Fin k)) (i : ℕ) (a : Fin k) (h : i < l.length) :
    (l.set i a).drop i = a :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons b t ih =>
    cases i with
    | zero => simp
    | succ i => simp at h; simp [ih i h]

theorem headI_drop (l : List (Fin k)) (i : ℕ) : (l.drop i).headI = l.getD i default := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

theorem head_tapeAt (l : List (Fin k)) (i : ℕ) : (tapeAt l i).head = l.getD i default := by
  simp [tapeAt, Tape.mk', ListBlank.head_mk, headI_drop]

omit [Inhabited (Fin k)] in
theorem take_succ_reverse (l : List (Fin k)) (i : ℕ) (h : i < l.length) :
    (l.take (i + 1)).reverse = l.get ⟨i, h⟩ :: (l.take i).reverse := by
  rw [List.take_succ, List.getElem?_eq_getElem h]
  simp

omit [Inhabited (Fin k)] in
theorem drop_eq_cons (l : List (Fin k)) (i : ℕ) (h : i < l.length) :
    l.drop i = l.get ⟨i, h⟩ :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem move_right_tapeAt (l : List (Fin k)) (i : ℕ) (h : i < l.length) :
    (tapeAt l i).move Dir.right = tapeAt l (i + 1) := by
  unfold tapeAt
  rw [Tape.move_right_mk', drop_eq_cons l i h, take_succ_reverse l i h]
  simp only [ListBlank.head_mk, ListBlank.tail_mk, ListBlank.cons_mk, List.headI_cons, List.tail_cons]

theorem move_left_tapeAt (l : List (Fin k)) (i : ℕ) (h0 : 0 < i) (h : i ≤ l.length) :
    (tapeAt l i).move Dir.left = tapeAt l (i - 1) := by
  unfold tapeAt
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < l.length := by omega
  rw [Tape.move_left_mk', take_succ_reverse l j hj]
  simp only [Nat.add_sub_cancel]
  rw [drop_eq_cons l j hj]
  simp only [ListBlank.head_mk, ListBlank.tail_mk, ListBlank.cons_mk, List.headI_cons, List.tail_cons]

theorem write_tapeAt (l : List (Fin k)) (i : ℕ) (a : Fin k) (h : i < l.length) :
    (tapeAt l i).write a = tapeAt (l.set i a) i := by
  unfold tapeAt
  rw [drop_eq_cons l i h, ← ListBlank.cons_mk, Tape.write_mk', ListBlank.cons_mk, take_set,
    drop_set l i a h]

theorem write_tapeAt_end (l : List (Fin k)) (a : Fin k) :
    (tapeAt l l.length).write a = tapeAt (l ++ [a]) l.length := by
  unfold tapeAt
  rw [List.drop_length, List.take_length, ← ListBlank.cons_head_tail (ListBlank.mk []), Tape.write_mk',
    List.take_left, List.drop_left, ListBlank.tail_mk, ListBlank.cons_mk]
  simp

/-- Reading a cell to the right of the head. -/
theorem tapeAt_nth (l : List (Fin k)) (i j : ℕ) :
    (tapeAt l i).nth (j : ℤ) = l.getD (i + j) default := by
  unfold tapeAt
  rw [Tape.mk'_nth_nat, ListBlank.nth_mk, ← List.getD_default_eq_getI, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- One machine step on a block tape, when the head is inside the block (`i < l.length`). -/
theorem step_tapeAt {n : ℕ} (M : Machine n k) (q q' : Fin n) (l : List (Fin k)) (i : ℕ)
    (h : i < l.length) (a : Fin k) (d : Dir)
    (hrow : M q (l.getD i default) = some (q', ⟨d, a⟩)) :
    step M ⟨q, tapeAt l i⟩ = some ⟨q', ((tapeAt l i).write a).move d⟩ := by
  have hh : (tapeAt l i).head = l.getD i default := head_tapeAt l i
  simp only [step, hh, hrow, Option.map_some']

end Multi
