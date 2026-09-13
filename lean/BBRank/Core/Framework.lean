import BBRank.Core.Copy
import BBRank.Core.Determinism

/-!
# The TMBuilder register-machine framework

Our ten 2-symbol machines are all output of Andrew Wade's TMBuilder
(`resources/turing_machine_explorer`), and they all share one framework of about 60 states —
only the decision DAG differs. Verifying that framework once therefore lifts every one of them
from *tested* to *verified*, leaving only the register program per problem; and for Markov that
part is already done, since `Markov/Halts.lean` is a statement about the register program alone
and mentions no machine.

## The tape

Confirmed by instrumenting the running 156-state Markov machine, and matching the invariants
Wade records in comments in `TMBuilder.py`:

```
1 [IP] ⟨state⟩ 0^z [REG BLOCK 1] 00 [REG] 0 [REG BLOCK 2]
```

* the leading `1` marks the left end;
* `IP` is the instruction pointer — a path in the decision DAG as a bit string, which *grows*
  as the program runs;
* `0^z` is a gap of two or three zeros, depending on the operation;
* each register is written `0` followed by `1^(v+1)`, so a register holding 0 is a single `1`;
* the separator of the *selected* register is `00` rather than `0`; if no `00` occurs the
  selection is conceptually past the last register, which is where every operation leaves it.

The boot lays out 201 register slots (`(01)^132 011 (01)^68`); a program uses what it declares
and the rest is spare room, because `DECNZ` shifts the register file one cell right each time
to make space for the growing IP.

## The operations, as Wade states them

```
SEL     1 [IP] 1.sel>   0^z [RB1] 0 [REG] 00 [RB2]  →  5.root> 1 [f₀ IP] 0^z [RB1] 00 [REG] 0 [RB2]
INC     1 [IP] 1.inc>   0^z [RB1] 00 [REG] 0 [RB2]  →  5.root> 1 [f₀ IP] 0^z [RB1] 0 [REG+1] 0 [RB2]
DECNZ   1 [IP] 1.decnz> 0^z [RB1] 00 [REG] 0 [RB2]  →  5.root> 1 [f₀ IP] 0^z 0 [RB1] 0 [REG−1] 0 [RB2] 0
        (REG = 0)                                   →  5.root> 1 [f₁ IP] 0^z 0 [RB1] 010 [RB2]
```

`SEL` moves the selection one register *left*, so the per-register entry points `3.r.inc` and
`3.r.decnz` are chains of `SEL`s walking the marker from the end of the file back to `r`. A
failing `DECNZ` breaks one extra level, which is what makes `decnz` an `if` as well as a
decrement — and what makes it unsafe as a label's neighbour (see `src/bb/tme.py`).

## Status

This file is `sorry`-free. It contains, in order:

* the tape representation and its length laws;
* `scan_right` / `scan_left`, the general fact that a state which rewrites what it reads and
  steps in a fixed direction crosses a whole region — every framework operation is built from
  these, so each one now only has to say *where* its walk stops;
* what `SEL` does to the register file, as a list identity (`regfile_sel_step`);
* the instruction-pointer surgery, validated against the running machine;
* the four machine-level obligations, as *definitions* of propositions rather than claimed
  theorems.

What remains is to discharge those four. With the scanning lemmas in place each is a matter of
locating the stopping points of the walks — the `00` marker on the way out, the double blank on
the way home — and then applying the list identities above.

## The instruction pointer is a path

The framework's state table settles what the pointer means. A decision-DAG node with sequence
`(car, cdr)` emits

```
name 0 → write 0, R, car      -- reading a 0 takes the car branch
name 1 → write 1, R, cdr      -- reading a 1 takes the cdr branch
```

so **each cell of the IP records which branch was taken**, 0 for car and 1 for cdr, and the
dispatcher replays the path by walking right along it. Past the end of the IP the tape is
blank, so a fresh descent reads 0, takes the car and *extends* the IP by a `0`: execution always
walks to the leftmost leaf. That is also why the instruction states are entered with a `0`
already appended.

The surgery is then read off the framework text:

```
6.break.0    0 → write 1, L, continue.0     flip a car-bit to a cdr-bit: "car done, take cdr"
             1 → write 0, L, break.0        erase deeper descents
6.break.k    0 → write 0, L, break.(k-1)    erase a level outright
             1 → write 0, L, break.k
6.continue.0 0 → write 0, L, dispatch.1     the walk home; preserves the tape
             1 → write 1, L, continue.0
6.continue.j 1 → write 0, L, continue.(j-1) pop j levels — restart a loop
             0 → write 0, L, continue.j
```

`break.0` is therefore sequential composition — finish the car, run the cdr — and `break.k` for
`k > 0` is the `k`-level exit that `break_L` compiles to. `continue.j` pops `j` cdr levels,
which is how a loop returns to its head. Note that the walks *zero* cells rather than removing
them, so after a `continue` the trailing zeros are re-read as car-descents and walked again;
that is why the pointer shrinks and then regrows.

These definitions were checked against the running 156-state Markov machine. Every one of the
**2610** pointer transitions in the first 3·10⁶ steps is `breakIP k` or `contIP j` followed by
some number of car-descents:

| surgery | count | | surgery | count |
|---|---|---|---|---|
| `break.0` | 2434 | | `continue.4,5,7,8,9` | 61 |
| `break.1` | 52 | | `continue.11,12` | 59 |
| `break.2`, `break.6` | 2 | | `continue.27` | 2 |

`break.0` dominating is the sequential composition of the decision DAG; `continue.27` is the
outermost round loop restarting. Nothing was left unexplained.
-/

namespace Multi
namespace Framework

open Turing

/-- A register holding `v` is written as `v + 1` ones. -/
def regCells (v : ℕ) : List (Fin 2) := List.replicate (v + 1) 1

/-- The register file. `sel` counts down: `0` marks the selected register, whose separator is
`00`; passing `regs.length` therefore means "no selection", which is where operations leave it. -/
def regfile : List ℕ → ℕ → List (Fin 2)
  | [], _ => []
  | v :: rest, 0 => (0 :: 0 :: regCells v) ++ regfile rest rest.length
  | v :: rest, s + 1 => (0 :: regCells v) ++ regfile rest s

/-- The whole tape: left marker, instruction pointer, gap, register file. -/
def tape (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) : List (Fin 2) :=
  1 :: (ip ++ List.replicate z 0 ++ regfile regs sel)

/-- Writing past a prefix. -/
theorem set_append_add {α : Type*} (A B : List α) (i : ℕ) (b : α) :
    (A ++ B).set (A.length + i) b = A ++ B.set i b := by
  induction A with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show t.length + 1 + i = (t.length + i) + 1 by omega, List.set_cons_succ, ih]

/-- A repeated element can be moved across its own run. -/
theorem replicate_append_cons {α : Type*} (n : ℕ) (a : α) (X : List α) :
    List.replicate n a ++ (a :: X) = a :: (List.replicate n a ++ X) := by
  induction n with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Reading past a prefix. -/
theorem getD_append_add {α : Type*} [Inhabited α] (A B : List α) (j : ℕ) :
    (A ++ B).getD (A.length + j) default = B.getD j default := by
  induction A with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show t.length + 1 + j = (t.length + j) + 1 by omega, List.getD_cons_succ, ih]

/-- Inside a run. -/
theorem getD_replicate_append {α : Type*} [Inhabited α] (m : ℕ) (x : α) (tail : List α)
    (i : ℕ) (h : i < m) : (List.replicate m x ++ tail).getD i default = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_replicate, if_pos h]
  rfl

/-- Past a run. -/
theorem getD_replicate_append_add {α : Type*} [Inhabited α] (m : ℕ) (x : α) (tail : List α)
    (j : ℕ) : (List.replicate m x ++ tail).getD (m + j) default = tail.getD j default := by
  have h := getD_append_add (List.replicate m x) tail j
  simpa using h

/-- Writing past a run. -/
theorem set_replicate_append_add {α : Type*} (m : ℕ) (x : α) (tail : List α) (j : ℕ) (b : α) :
    (List.replicate m x ++ tail).set (m + j) b = List.replicate m x ++ tail.set j b := by
  have h := set_append_add (List.replicate m x) tail j b
  simpa using h

/-! Reading and writing a window `P ++ (x^m ++ tail)`, which is the shape every register-file
walk works in: a prefix already dealt with, the current run, and everything after it. -/

theorem getD_window_lt {α : Type*} [Inhabited α] (P : List α) (m : ℕ) (x : α) (tail : List α)
    (i : ℕ) (h : i < m) :
    (P ++ (List.replicate m x ++ tail)).getD (P.length + i) default = x := by
  rw [getD_append_add]
  exact getD_replicate_append m x tail i h

theorem getD_window {α : Type*} [Inhabited α] (P : List α) (m : ℕ) (x : α) (tail : List α)
    (k : ℕ) :
    (P ++ (List.replicate m x ++ tail)).getD (P.length + m + k) default = tail.getD k default := by
  rw [show P.length + m + k = P.length + (m + k) by omega, getD_append_add,
    getD_replicate_append_add]

theorem set_window {α : Type*} (P : List α) (m : ℕ) (x : α) (tail : List α) (k : ℕ) (b : α) :
    (P ++ (List.replicate m x ++ tail)).set (P.length + m + k) b
      = P ++ (List.replicate m x ++ tail.set k b) := by
  rw [show P.length + m + k = P.length + (m + k) by omega, set_append_add,
    set_replicate_append_add]

/-- Blanking the last cell of a run. -/
theorem set_replicate_last {α : Type*} (m : ℕ) (x b : α) :
    (List.replicate (m + 1) x).set m b = List.replicate m x ++ [b] := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.set_cons_succ, ih, List.replicate_succ, List.cons_append]

/-- Writing inside a prefix. -/
theorem set_append_lt {α : Type*} (A B : List α) (i : ℕ) (b : α) (h : i < A.length) :
    (A ++ B).set i b = A.set i b ++ B := by
  induction A generalizing i with
  | nil => simp at h
  | cons x t ih =>
    cases i with
    | zero => simp
    | succ j => simpa using ih j (by simpa using h)

/-- The tape with the register file left abstract. Writing into the file is then a `List.set`
on the file itself (`tapeR_set`), which is what lets the flips of `SEL` be stated structurally
rather than by absolute index. -/
def tapeR (X : List (Fin 2)) (z : ℕ) (file : List (Fin 2)) : List (Fin 2) :=
  1 :: (X ++ List.replicate z 0 ++ file)

theorem tape_eq_tapeR (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    tape X z regs sel = tapeR X z (regfile regs sel) := rfl

/-- Writing a cell of the register file. -/
theorem tapeR_set (X : List (Fin 2)) (z : ℕ) (file : List (Fin 2)) (i : ℕ) (b : Fin 2) :
    (tapeR X z file).set (1 + X.length + z + i) b = tapeR X z (file.set i b) := by
  simp only [tapeR, List.append_assoc]
  rw [show 1 + X.length + z + i = (X.length + z + i) + 1 by omega, List.set_cons_succ,
    show X.length + z + i = X.length + (z + i) by omega,
    set_append_add X (List.replicate z 0 ++ file) (z + i) b,
    show z + i = (List.replicate z (0 : Fin 2)).length + i by simp,
    set_append_add (List.replicate z (0 : Fin 2)) file i b]

/-- A configuration in state `q` with the head just past the instruction pointer. -/
def cfg {n : ℕ} (q : Fin n) (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) : Cfg n 2 :=
  ⟨q, tapeAt (tape ip z regs sel) (1 + ip.length)⟩

@[simp] theorem regCells_length (v : ℕ) : (regCells v).length = v + 1 := by
  simp [regCells]

/-- A register block never contains the blank. -/
theorem regCells_ne_zero {v : ℕ} {x : Fin 2} (h : x ∈ regCells v) : x ≠ 0 := by
  rw [regCells] at h
  rw [List.eq_of_mem_replicate h]
  decide

/-- With no register selected: one separator and one cell per register, plus the values. -/
theorem regfile_length_unsel (regs : List ℕ) :
    (regfile regs regs.length).length = 2 * regs.length + regs.sum := by
  induction regs with
  | nil => rfl
  | cons v rest ih =>
    show (regfile (v :: rest) (rest.length + 1)).length = _
    rw [regfile]
    simp only [List.length_append, List.length_cons, regCells_length, ih]
    simp [List.sum_cons]
    ring

/-- With a register selected the file is one cell longer, for the second separator. -/
theorem regfile_length (regs : List ℕ) (sel : ℕ) (h : sel < regs.length) :
    (regfile regs sel).length = 2 * regs.length + regs.sum + 1 := by
  induction regs generalizing sel with
  | nil => simp at h
  | cons v rest ih =>
    cases sel with
    | zero =>
      rw [regfile]
      simp only [List.length_append, List.length_cons, regCells_length, regfile_length_unsel]
      simp [List.sum_cons]
      ring
    | succ s =>
      rw [regfile]
      have hs : s < rest.length := by simpa using h
      simp only [List.length_append, List.length_cons, regCells_length, ih s hs]
      simp [List.sum_cons]
      ring

/-- The head sits on the first cell of the gap, which is blank when the gap is non-empty. -/
theorem head_blank (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (hz : 0 < z) :
    (tape ip z regs sel).getD (1 + ip.length) default = 0 := by
  have : (tape ip z regs sel) = (1 :: ip) ++ (List.replicate z 0 ++ regfile regs sel) := by
    simp [tape, List.append_assoc]
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons]
  have : 1 + ip.length - (ip.length + 1) = 0 := by omega
  rw [this]
  cases z with
  | zero => omega
  | succ z =>
    rw [List.replicate_succ, List.cons_append]
    simp

/-- Reading a cell of a suffix. -/
theorem getD_drop_add {α : Type*} [Inhabited α] (l : List α) (F i : ℕ) :
    (l.drop F).getD i default = l.getD (F + i) default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The register file is what remains after the marker, the pointer and the gap. -/
theorem tape_drop_file (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    (tape X z regs sel).drop (1 + X.length + z) = regfile regs sel := by
  simp only [tape, List.append_assoc]
  rw [show 1 + X.length + z = 1 + (X.length + z) by omega, ← List.drop_drop]
  simp [List.drop_append_of_le_length, List.drop_append]

/-- The file's first cell is a separator, so a `SEL` always steps over it. -/
theorem regfile_head_zero (regs : List ℕ) (sel : ℕ) (h : regs ≠ []) :
    (regfile regs sel).getD 0 default = 0 := by
  cases regs with
  | nil => exact absurd rfl h
  | cons v rest => cases sel <;> simp [regfile]

/-- A cell of the register file, addressed on the tape. -/
theorem tape_file_cell (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel i : ℕ) :
    (tape X z regs sel).getD (1 + X.length + z + i) default = (regfile regs sel).getD i default := by
  rw [← getD_drop_add, tape_drop_file]

/-- With a register selected further along, the file opens `0 1 …`: a separator then a run. -/
theorem regfile_second_one (regs : List ℕ) (sel : ℕ) (h : regs ≠ []) (hsel : 0 < sel) :
    (regfile regs sel).getD 1 default = 1 := by
  cases regs with
  | nil => exact absurd rfl h
  | cons v rest =>
    cases sel with
    | zero => omega
    | succ s => simp [regfile, regCells, List.replicate_succ]

/-- Overwriting the cell just past a prefix. -/
theorem set_append_zero {α : Type*} (A : List α) (b : α) (B : List α) (v : α) :
    (A ++ b :: B).set A.length v = A ++ v :: B := by
  induction A with
  | nil => simp
  | cons a t ih => simp [ih]

@[simp] theorem tape_length (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    (tape X z regs sel).length = X.length + z + (regfile regs sel).length + 1 := by
  simp [tape]; omega

/-- Reading the cell just past a prefix. -/
theorem getD_append_zero {α : Type*} [Inhabited α] (A : List α) (b : α) (B : List α) :
    (A ++ b :: B).getD A.length default = b := by
  induction A with
  | nil => simp
  | cons a t ih => simpa using ih

/-- The pointer's last cell. -/
theorem tape_last_cell (X : List (Fin 2)) (a : Fin 2) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    (tape (X ++ [a]) z regs sel).getD (X.length + 1) default = a := by
  simp only [tape, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  rw [List.getD_cons_succ]
  exact getD_append_zero X a _

/-- Rewriting the pointer's last cell. -/
theorem tape_set_last (X : List (Fin 2)) (a b : Fin 2) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    (tape (X ++ [a]) z regs sel).set (X.length + 1) b = tape (X ++ [b]) z regs sel := by
  simp only [tape, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  rw [List.set_cons_succ, set_append_zero X a (List.replicate z 0 ++ regfile regs sel) b]

/-- A blank at the end of the pointer is the same as a longer gap. -/
theorem tape_trailing_zero (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    tape (X ++ [0]) z regs sel = tape X (z + 1) regs sel := by
  simp [tape, List.replicate_succ, List.append_assoc]

/-- The tape split at the register file, with the file's first two cells folded into the
prefix — the shape `shift_block` works in. -/
theorem tapeR_split_two (X : List (Fin 2)) (z : ℕ) (b c : Fin 2) (W : List (Fin 2)) :
    tapeR X z (b :: c :: W) = (1 :: ((X ++ List.replicate z 0) ++ [b, c])) ++ W := by
  simp [tapeR, List.append_assoc]

@[simp] theorem tapeR_split_two_length (X : List (Fin 2)) (z : ℕ) (b c : Fin 2) :
    (1 :: ((X ++ List.replicate z 0) ++ [b, c])).length = 1 + X.length + z + 2 := by
  simp
  omega

/-- A blank at the head of the register file is the same as a longer gap — the shift's cell. -/
theorem tapeR_cons_zero (X : List (Fin 2)) (z : ℕ) (F : List (Fin 2)) (hz : 1 ≤ z) :
    tapeR X (z - 1) (0 :: F) = tapeR X z F := by
  simp only [tapeR, List.append_assoc]
  congr 2
  rw [show (0 : Fin 2) :: F = [0] ++ F from rfl, ← List.append_assoc, ← List.replicate_succ']
  congr 2
  omega

/-- Trailing blanks do not change the tape, so a walk that needs room past the end of the
register file may simply pad the list. `DECNZ` needs this: it writes a 1 one cell beyond the
file and erases it again on the way out. -/
theorem tapeAt_append_blanks {k : ℕ} [Inhabited (Fin k)] (l : List (Fin k)) (i t : ℕ)
    (h : i ≤ l.length) :
    tapeAt (l ++ List.replicate t default) i = tapeAt l i := by
  unfold tapeAt
  congr 1
  · rw [List.take_append_of_le_length h]
  · rw [List.drop_append_of_le_length h]
    exact Quotient.sound (Or.inr ⟨t, rfl⟩)

/-- Blank cells *before* the tape shift the indexing but do not change the tape. The dispatch
walk needs this: it runs left past the left-hand marker, over blank tape, before turning round —
which is how it recognises the end of the instruction pointer. -/
theorem tapeAt_blanks_append {k : ℕ} [Inhabited (Fin k)] (l : List (Fin k)) (i n : ℕ) :
    tapeAt (List.replicate n default ++ l) (n + i) = tapeAt l i := by
  unfold tapeAt
  congr 1
  · rw [List.take_append_eq_append_take]
    simp only [List.length_replicate, Nat.add_sub_cancel_left, List.take_of_length_le
      (by simp : (List.replicate n (default : Fin k)).length ≤ n + i), List.reverse_append]
    exact Quotient.sound (Or.inr ⟨n, by simp⟩)
  · rw [List.drop_append_eq_append_drop]
    simp

/-- The tape with blank cells past the register file. `DECNZ` needs two of them: it writes a 1
one cell beyond the last register and reads the cell after that before erasing it again. Since
trailing blanks do not change the tape, every lemma stated on `tape` transports here. -/
def tapeP (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel t : ℕ) : List (Fin 2) :=
  tape X z regs sel ++ List.replicate t 0

theorem tapeAt_tapeP (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel t i : ℕ)
    (h : i ≤ (tape X z regs sel).length) :
    tapeAt (tapeP X z regs sel t) i = tapeAt (tape X z regs sel) i :=
  tapeAt_append_blanks _ i t h

@[simp] theorem tapeP_length (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel t : ℕ) :
    (tapeP X z regs sel t).length = X.length + z + (regfile regs sel).length + 1 + t := by
  simp [tapeP]

/-- Reading a cell of the padded tape, inside the file. -/
theorem tapeP_file_cell (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel t i : ℕ)
    (h : i < (regfile regs sel).length) :
    (tapeP X z regs sel t).getD (1 + X.length + z + i) default
      = (regfile regs sel).getD i default := by
  rw [tapeP, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [tape_length]; omega), ← List.getD_eq_getElem?_getD,
    tape_file_cell]

/-- Reading one of the trailing blanks. -/
theorem tapeP_pad_cell (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel t j : ℕ) (h : j < t) :
    (tapeP X z regs sel t).getD ((tape X z regs sel).length + j) default = 0 := by
  rw [tapeP, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getElem?_replicate, if_pos h]
  rfl

/-! ### Running the machine on a list

`Turing.Tape` is a quotient, so `native_decide` cannot evaluate it and a long fixed run — the
boot is 41 871 steps — cannot be discharged by computation. But every configuration in this
development has the form `tapeAt l i`, and `l` with `i` is an ordinary computable pair. `lstep`
runs the machine on that representation and `lstep_sound` lifts it, so a long run can be checked
by evaluation and then transported.

The head must stay inside the list; the boot's does, once the list is padded on the left.
-/

/-- One step, on the list representation. -/
def lstep (M : Machine n 2) (c : Fin n × List (Fin 2) × ℕ) : Option (Fin n × List (Fin 2) × ℕ) :=
  match M c.1 (c.2.1.getD c.2.2 default) with
  | none => none
  | some (q', st) =>
      some (q', c.2.1.set c.2.2 st.write,
        match st.move with | Dir.right => c.2.2 + 1 | Dir.left => c.2.2 - 1)

/-- `n` steps on the list representation. -/
def lsteps (M : Machine n 2) : ℕ → Option (Fin n × List (Fin 2) × ℕ) →
    Option (Fin n × List (Fin 2) × ℕ)
  | 0, c => c
  | m + 1, c => lsteps M m (c.bind (lstep M))

/-- A list-level step is a machine step. The head must be inside the list, and must not fall off
the left-hand end. -/
theorem lstep_sound (M : Machine n 2) (q q' : Fin n) (l l' : List (Fin 2)) (i i' : ℕ)
    (hi : i < l.length) (hi0 : 0 < i)
    (h : lstep M (q, l, i) = some (q', l', i')) :
    step M ⟨q, tapeAt l i⟩ = some ⟨q', tapeAt l' i'⟩ := by
  unfold lstep at h
  cases hrow : M q (l.getD i default) with
  | none => rw [hrow] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨qq, d, w⟩ := p
    rw [hrow] at h
    cases d with
    | right =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hstep := step_tapeAt M q qq l i hi w Dir.right (by rw [hrow])
      rw [write_tapeAt l i _ hi, move_right_tapeAt _ i (by simpa using hi)] at hstep
      exact hstep
    | left =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hstep := step_tapeAt M q qq l i hi w Dir.left (by rw [hrow])
      rw [write_tapeAt l i _ hi, move_left_tapeAt _ i hi0 (by simpa using le_of_lt hi)] at hstep
      exact hstep

/-- A checked list-level run: it refuses to continue if the head would leave the list, so one
evaluation both runs the machine and discharges the side condition. Without this the bounds
would have to be re-checked at every prefix, which is quadratic and hopeless for a run of
40 000 steps. -/
def lrun (M : Machine n 2) : ℕ → Option (Fin n × List (Fin 2) × ℕ) →
    Option (Fin n × List (Fin 2) × ℕ)
  | 0, c => c
  | _ + 1, none => none
  | m + 1, some (q, l, i) =>
      if 0 < i ∧ i < l.length then lrun M m (lstep M (q, l, i)) else none

/-- **A checked list-level run is a machine run.** -/
theorem lrun_sound (M : Machine n 2) :
    ∀ (m : ℕ) (q : Fin n) (l : List (Fin 2)) (i : ℕ) (q' : Fin n) (l' : List (Fin 2)) (i' : ℕ),
      lrun M m (some (q, l, i)) = some (q', l', i') →
      steps M m (some ⟨q, tapeAt l i⟩) = some ⟨q', tapeAt l' i'⟩ := by
  intro m
  induction m with
  | zero =>
    intro q l i q' l' i' h
    rw [lrun] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | succ m ih =>
    intro q l i q' l' i' h
    rw [lrun] at h
    by_cases hb : 0 < i ∧ i < l.length
    · rw [if_pos hb] at h
      cases hstep : lstep M (q, l, i) with
      | none =>
        rw [hstep] at h
        cases m with
        | zero => simp [lrun] at h
        | succ mm => simp [lrun] at h
      | some c1 =>
        obtain ⟨q1, l1, i1⟩ := c1
        rw [hstep] at h
        have hsound := lstep_sound M q q1 l l1 i i1 hb.2 hb.1 hstep
        rw [steps_succ]
        simp only [Option.some_bind, hsound]
        exact ih q1 l1 i1 q' l' i' h
    · rw [if_neg hb] at h
      exact absurd h (by simp)

@[simp] theorem lsteps_none (M : Machine n 2) (m : ℕ) : lsteps M m none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lsteps]; simpa using ih

/-- **A list-level run is a machine run.** The hypothesis is that the head never leaves the list
along the way, which for a fixed run is itself checkable by evaluation. -/
theorem lsteps_sound (M : Machine n 2) :
    ∀ (m : ℕ) (q : Fin n) (l : List (Fin 2)) (i : ℕ) (q' : Fin n) (l' : List (Fin 2)) (i' : ℕ),
      (∀ s, s < m → ∀ qq ll ii, lsteps M s (some (q, l, i)) = some (qq, ll, ii) →
        0 < ii ∧ ii < ll.length) →
      lsteps M m (some (q, l, i)) = some (q', l', i') →
      steps M m (some ⟨q, tapeAt l i⟩) = some ⟨q', tapeAt l' i'⟩ := by
  intro m
  induction m with
  | zero =>
    intro q l i q' l' i' _ h
    rw [lsteps] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | succ m ih =>
    intro q l i q' l' i' hb h
    obtain ⟨hi0, hil⟩ := hb 0 (by omega) q l i (by rw [lsteps])
    rw [lsteps] at h
    simp only [Option.some_bind] at h
    cases hstep : lstep M (q, l, i) with
    | none => rw [hstep] at h; simp at h
    | some c1 =>
      obtain ⟨q1, l1, i1⟩ := c1
      rw [hstep] at h
      have hsound := lstep_sound M q q1 l l1 i i1 hil hi0 hstep
      have hb' : ∀ s, s < m → ∀ qq ll ii, lsteps M s (some (q1, l1, i1)) = some (qq, ll, ii) →
          0 < ii ∧ ii < ll.length := by
        intro s hs qq ll ii hrun
        refine hb (s + 1) (by omega) qq ll ii ?_
        rw [lsteps]
        simp only [Option.some_bind, hstep]
        simpa using hrun
      rw [steps_succ]
      simp only [Option.some_bind, hsound]
      simpa using ih q1 l1 i1 q' l' i' hb' h

/-- The blank tape, with the head anywhere inside a run of blanks. This is the shape the boot
starts from, padded far enough that its head never leaves the list. -/
theorem tapeAt_blank {k : ℕ} [Inhabited (Fin k)] (N i : ℕ) (h : i ≤ N) :
    tapeAt (List.replicate N (default : Fin k)) i = Turing.Tape.mk₁ [] := by
  unfold tapeAt Turing.Tape.mk₁ Turing.Tape.mk₂
  have hL : Turing.ListBlank.mk ((List.replicate N (default : Fin k)).take i).reverse
      = Turing.ListBlank.mk ([] : List (Fin k)) := by
    rw [List.take_replicate]
    simp only [List.reverse_replicate]
    exact Quotient.sound (Or.inr ⟨min i N, by simp⟩)
  have hR : Turing.ListBlank.mk ((List.replicate N (default : Fin k)).drop i)
      = Turing.ListBlank.mk ([] : List (Fin k)) := by
    rw [List.drop_replicate]
    exact Quotient.sound (Or.inr ⟨N - i, by simp⟩)
  rw [hL, hR]

/-- The padded tape from the file onwards. -/
theorem tapeP_drop_file (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel t : ℕ) :
    (tapeP X z regs sel t).drop (1 + X.length + z) = regfile regs sel ++ List.replicate t 0 := by
  rw [tapeP, List.drop_append_of_le_length (by rw [tape_length]; omega), tape_drop_file]

/-- Writing inside the file of the padded tape. -/
theorem tapeP_set (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel t i : ℕ) (b : Fin 2) :
    (tapeP X z regs sel t).set (1 + X.length + z + i) b
      = tapeR X z ((regfile regs sel ++ List.replicate t 0).set i b) := by
  simp only [tapeP, tape, tapeR, List.append_assoc, List.cons_append]
  rw [show 1 + X.length + z + i = (X.length + z + i) + 1 by omega, List.set_cons_succ,
    ← List.append_assoc X, show X.length + z + i = (X ++ List.replicate z 0).length + i by simp,
    set_append_add, List.append_assoc]

/-! ### Scanning

Every framework operation is a walk that crosses a region of the tape without changing it: the
gap, a register run, the whole register file on the way home. `scan_right` and `scan_left` do
that once and for all, so each operation only has to say *where* its walk stops.
-/

/-- Writing the symbol that is already there changes nothing. -/
theorem set_getD_self {k : ℕ} [Inhabited (Fin k)] (l : List (Fin k)) (i : ℕ) (h : i < l.length) :
    l.set i (l.getD i default) = l := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_set]
  by_cases e : i = j
  · subst e; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [e]

/-- One step that rewrites the cell it reads and moves right. -/
theorem step_same_right {n k : ℕ} [Inhabited (Fin k)] (M : Machine n k) (q q' : Fin n)
    (l : List (Fin k)) (i : ℕ) (h : i < l.length)
    (hrow : M q (l.getD i default) = some (q', ⟨Dir.right, l.getD i default⟩)) :
    ReachesM M ⟨q, tapeAt l i⟩ ⟨q', tapeAt l (i + 1)⟩ := by
  have hstep := step_tapeAt M q q' l i h (l.getD i default) Dir.right hrow
  rw [write_tapeAt l i _ h, set_getD_self l i h, move_right_tapeAt l i h] at hstep
  exact ReachesM.of_step M hstep

/-- One step that rewrites the cell it reads and moves left. -/
theorem step_same_left {n k : ℕ} [Inhabited (Fin k)] (M : Machine n k) (q q' : Fin n)
    (l : List (Fin k)) (i : ℕ) (h : i < l.length) (h0 : 0 < i)
    (hrow : M q (l.getD i default) = some (q', ⟨Dir.left, l.getD i default⟩)) :
    ReachesM M ⟨q, tapeAt l i⟩ ⟨q', tapeAt l (i - 1)⟩ := by
  have hstep := step_tapeAt M q q' l i h (l.getD i default) Dir.left hrow
  rw [write_tapeAt l i _ h, set_getD_self l i h, move_left_tapeAt l i h0 (by omega)] at hstep
  exact ReachesM.of_step M hstep

/-- One step that writes a new symbol and moves right. -/
theorem step_write_right {n k : ℕ} [Inhabited (Fin k)] (M : Machine n k) (q q' : Fin n)
    (l : List (Fin k)) (i : ℕ) (h : i < l.length) (a : Fin k)
    (hrow : M q (l.getD i default) = some (q', ⟨Dir.right, a⟩)) :
    ReachesM M ⟨q, tapeAt l i⟩ ⟨q', tapeAt (l.set i a) (i + 1)⟩ := by
  have hstep := step_tapeAt M q q' l i h a Dir.right hrow
  rw [write_tapeAt l i _ h, move_right_tapeAt _ i (by simpa using h)] at hstep
  exact ReachesM.of_step M hstep

/-- One step that writes a new symbol and moves left. -/
theorem step_write_left {n k : ℕ} [Inhabited (Fin k)] (M : Machine n k) (q q' : Fin n)
    (l : List (Fin k)) (i : ℕ) (h : i < l.length) (h0 : 0 < i) (a : Fin k)
    (hrow : M q (l.getD i default) = some (q', ⟨Dir.left, a⟩)) :
    ReachesM M ⟨q, tapeAt l i⟩ ⟨q', tapeAt (l.set i a) (i - 1)⟩ := by
  have hstep := step_tapeAt M q q' l i h a Dir.left hrow
  rw [write_tapeAt l i _ h, move_left_tapeAt _ i h0 (by simpa using le_of_lt h)] at hstep
  exact ReachesM.of_step M hstep

/-- A state that rewrites each cell it sees and steps right crosses the whole region. -/
theorem scan_right {n k : ℕ} [Inhabited (Fin k)] (M : Machine n k) (q : Fin n) (l : List (Fin k))
    (m : ℕ) : ∀ i, i + m ≤ l.length →
      (∀ j, i ≤ j → j < i + m →
        M q (l.getD j default) = some (q, ⟨Dir.right, l.getD j default⟩)) →
      ReachesM M ⟨q, tapeAt l i⟩ ⟨q, tapeAt l (i + m)⟩ := by
  induction m with
  | zero => intro i _ _; simpa using ReachesM.refl M _
  | succ m ih =>
    intro i hlen h
    have hi : i < l.length := by omega
    have hstep := step_tapeAt M q q l i hi (l.getD i default) Dir.right (h i (le_refl _) (by omega))
    have hw : ((tapeAt l i).write (l.getD i default)).move Dir.right = tapeAt l (i + 1) := by
      rw [write_tapeAt l i _ hi, set_getD_self l i hi, move_right_tapeAt l i hi]
    rw [hw] at hstep
    have h1 : ReachesM M ⟨q, tapeAt l i⟩ ⟨q, tapeAt l (i + 1)⟩ := ReachesM.of_step M hstep
    have h2 := ih (i + 1) (by omega) (fun j hj hj' => h j (by omega) (by omega))
    refine (h1.trans M h2).cast M ?_
    have : i + 1 + m = i + (m + 1) := by omega
    rw [this]

/-- The same walking left. The head stays inside the block, so `m ≤ i` and `i < l.length`. -/
theorem scan_left {n k : ℕ} [Inhabited (Fin k)] (M : Machine n k) (q : Fin n) (l : List (Fin k))
    (m : ℕ) : ∀ i, i < l.length → m ≤ i →
      (∀ j, i - m < j → j ≤ i →
        M q (l.getD j default) = some (q, ⟨Dir.left, l.getD j default⟩)) →
      ReachesM M ⟨q, tapeAt l i⟩ ⟨q, tapeAt l (i - m)⟩ := by
  induction m with
  | zero => intro i _ _ _; simpa using ReachesM.refl M _
  | succ m ih =>
    intro i hlen hm h
    have hstep := step_tapeAt M q q l i hlen (l.getD i default) Dir.left
      (h i (by omega) (le_refl _))
    have hw : ((tapeAt l i).write (l.getD i default)).move Dir.left = tapeAt l (i - 1) := by
      rw [write_tapeAt l i _ hlen, set_getD_self l i hlen,
        move_left_tapeAt l i (by omega) (by omega)]
    rw [hw] at hstep
    have h1 : ReachesM M ⟨q, tapeAt l i⟩ ⟨q, tapeAt l (i - 1)⟩ := ReachesM.of_step M hstep
    have h2 := ih (i - 1) (by omega) (by omega) (fun j hj hj' => h j (by omega) (by omega))
    refine (h1.trans M h2).cast M ?_
    have : i - 1 - m = i - (m + 1) := by omega
    rw [this]

/-- Every cell of the gap is blank. -/
theorem tape_gap_zero (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (j : ℕ)
    (h1 : 1 + ip.length ≤ j) (h2 : j < 1 + ip.length + z) :
    (tape ip z regs sel).getD j default = 0 := by
  have hsplit : tape ip z regs sel
      = (1 :: ip) ++ (List.replicate z 0 ++ regfile regs sel) := by
    simp [tape, List.append_assoc]
  rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_replicate]
  simp only [if_pos (by omega : j - (ip.length + 1) < z)]
  rfl

/-- Writing the end-of-IP mark into the first gap cell is the same as lengthening the pointer
by a `1` and shortening the gap — which is exactly how `break` later finds the end. -/
theorem tape_mark (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (hz : 0 < z) :
    (tape ip z regs sel).set (1 + ip.length) 1 = tape (ip ++ [1]) (z - 1) regs sel := by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  simp only [tape, List.replicate_succ, Nat.add_sub_cancel, List.append_assoc,
    List.cons_append, List.nil_append]
  rw [show 1 + ip.length = ip.length + 1 by omega, List.set_cons_succ,
    set_append_zero ip 0 (List.replicate y 0 ++ regfile regs sel) 1]

/-- **The opening move of every register operation.** Mark the end of the instruction pointer,
then cross the rest of the gap, arriving on the first cell of the register file. -/
theorem mark_and_cross_gap {n : ℕ} (M : Machine n 2) (q qb : Fin n)
    (hmark : M q 0 = some (qb, ⟨Dir.right, 1⟩))
    (hskip : M qb 0 = some (qb, ⟨Dir.right, 0⟩))
    (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (hz : 0 < z) :
    ReachesM M (cfg q ip z regs sel)
      ⟨qb, tapeAt (tape (ip ++ [1]) (z - 1) regs sel) (1 + ip.length + z)⟩ := by
  have hlen : (tape ip z regs sel).length = 1 + ip.length + z + (regfile regs sel).length := by
    simp [tape]; omega
  have hi : 1 + ip.length < (tape ip z regs sel).length := by omega
  have hcell : (tape ip z regs sel).getD (1 + ip.length) default = 0 :=
    tape_gap_zero ip z regs sel _ (le_refl _) (by omega)
  -- one step: write the mark and move right
  have hstep := step_tapeAt M q qb (tape ip z regs sel) (1 + ip.length) hi 1 Dir.right
    (by rw [hcell]; exact hmark)
  rw [write_tapeAt _ _ _ hi, tape_mark ip z regs sel hz,
    move_right_tapeAt _ _ (by rw [← tape_mark ip z regs sel hz]; simpa using hi)] at hstep
  have h1 : ReachesM M (cfg q ip z regs sel)
      ⟨qb, tapeAt (tape (ip ++ [1]) (z - 1) regs sel) (1 + ip.length + 1)⟩ :=
    ReachesM.of_step M hstep
  -- then cross the remaining z − 1 blanks
  have hlen2 : (tape (ip ++ [1]) (z - 1) regs sel).length
      = 1 + ip.length + z + (regfile regs sel).length := by
    simp [tape]; omega
  have h2 := scan_right M qb (tape (ip ++ [1]) (z - 1) regs sel) (z - 1) (1 + ip.length + 1)
    (by omega)
    (fun j hj hj' => by
      rw [tape_gap_zero (ip ++ [1]) (z - 1) regs sel j (by simp; omega) (by simp; omega)]
      exact hskip)
  refine (h1.trans M h2).cast M ?_
  congr 2
  omega

/-! ### Finding the `00`

The marker scan alternates between two states: `qc` crosses a run of ones, and on the separator
hands over to `qd`, which looks at the cell after it. A one there means an ordinary separator
and the scan continues; a zero means the `00`, and the scan turns back onto its first cell.

These are the two steps of that loop, stated over an arbitrary tape so that the register-file
structure enters only through the cell hypotheses. Iterating the first over the registers before
the selected one, then applying the second, is the whole scan.
-/

section MarkerScan

variable {n : ℕ} (M : Machine n 2) (qc qd qe : Fin n)
  (hc1 : M qc 1 = some (qc, ⟨Dir.right, 1⟩))
  (hc0 : M qc 0 = some (qd, ⟨Dir.right, 0⟩))
  (hd1 : M qd 1 = some (qc, ⟨Dir.right, 1⟩))
  (hd0 : M qd 0 = some (qe, ⟨Dir.left, 0⟩))

include hc1 hc0 hd1 in
/-- One ordinary register consumed: cross its run, cross the separator, and step onto the next
run — back in `qc`, ready for the next register. -/
theorem scan_one_register (l : List (Fin 2)) (i m : ℕ) (hlen : i + m + 2 ≤ l.length)
    (hrun : ∀ j, i ≤ j → j < i + m → l.getD j default = 1)
    (hsep : l.getD (i + m) default = 0)
    (hnext : l.getD (i + m + 1) default = 1) :
    ReachesM M ⟨qc, tapeAt l i⟩ ⟨qc, tapeAt l (i + m + 2)⟩ := by
  have h1 := scan_right M qc l m i (by omega)
    (fun j hj hj' => by rw [hrun j hj hj']; exact hc1)
  have h2 := step_same_right M qc qd l (i + m) (by omega) (by rw [hsep]; exact hc0)
  have h3 := step_same_right M qd qc l (i + m + 1) (by omega) (by rw [hnext]; exact hd1)
  exact (h1.trans M h2).trans M h3

include hc1 hc0 in
/-- Cross a run and its separator, landing in `qd` on the cell after it. This is the point every
operation's outward scan reaches; what happens next is what distinguishes them. -/
theorem scan_to_double (l : List (Fin 2)) (i m : ℕ) (hlen : i + m + 1 ≤ l.length)
    (hrun : ∀ j, i ≤ j → j < i + m → l.getD j default = 1)
    (hsep : l.getD (i + m) default = 0) :
    ReachesM M ⟨qc, tapeAt l i⟩ ⟨qd, tapeAt l (i + m + 1)⟩ := by
  have h1 := scan_right M qc l m i (by omega)
    (fun j hj hj' => by rw [hrun j hj hj']; exact hc1)
  have h2 := step_same_right M qc qd l (i + m) (by omega) (by rw [hsep]; exact hc0)
  exact h1.trans M h2

include hc1 hc0 hd0 in
/-- The scan ends: after the run comes `00`, and the head turns back onto its first cell. -/
theorem scan_to_marker (l : List (Fin 2)) (i m : ℕ) (hlen : i + m + 2 ≤ l.length)
    (hrun : ∀ j, i ≤ j → j < i + m → l.getD j default = 1)
    (hsep : l.getD (i + m) default = 0)
    (hmark : l.getD (i + m + 1) default = 0) :
    ReachesM M ⟨qc, tapeAt l i⟩ ⟨qe, tapeAt l (i + m)⟩ := by
  have h1 := scan_right M qc l m i (by omega)
    (fun j hj hj' => by rw [hrun j hj hj']; exact hc1)
  have h2 := step_same_right M qc qd l (i + m) (by omega) (by rw [hsep]; exact hc0)
  have h3 := step_same_left M qd qe l (i + m + 1) (by omega) (by omega)
    (by rw [hmark]; exact hd0)
  simp only [Nat.add_sub_cancel] at h3
  exact (h1.trans M h2).trans M h3

end MarkerScan

/-! ### What SEL does to the register file

Read off the framework's states, `SEL` scans right for the `00`, flips its first cell to `1`
— which lengthens the run to its left — then walks back left to that run's separator and flips
the run's first cell to `0`, recreating `00` one register earlier. The register's *value* is
preserved: it loses a cell at the front and gains one at the back.

At the level of the encoding that is the local rewrite

```
[0] ++ 1^(a+1) ++ [0,0] ++ 1^(b+1)   ↦   [0,0] ++ 1^(a+1) ++ [0] ++ 1^(b+1)
```

and the two lemmas below say that this is exactly the step from selection `s` to `s − 1`. The
machine-level obligation `SelSpec` then reduces to "the walks stop in the right places", which
is a separate induction.
-/

/-- The register file with nothing selected. -/
def regfileNS : List ℕ → List (Fin 2)
  | [] => []
  | v :: rest => (0 :: regCells v) ++ regfileNS rest

theorem regfileNS_append (l m : List ℕ) :
    regfileNS (l ++ m) = regfileNS l ++ regfileNS m := by
  induction l with
  | nil => simp [regfileNS]
  | cons v rest ih => simp [regfileNS, ih, List.append_assoc]

/-- Passing `regs.length` as the selection means "nothing selected". -/
theorem regfile_unsel (regs : List ℕ) : regfile regs regs.length = regfileNS regs := by
  induction regs with
  | nil => rfl
  | cons v rest ih =>
    show regfile (v :: rest) (rest.length + 1) = _
    rw [regfile, ih, regfileNS]

/-- The file splits at the selected register: everything before it is unselected, the selected
register carries the double separator, and everything after is unselected. -/
theorem regfile_split (pre : List ℕ) (a : ℕ) (post : List ℕ) :
    regfile (pre ++ a :: post) pre.length
      = regfileNS pre ++ (0 :: 0 :: regCells a) ++ regfileNS post := by
  induction pre with
  | nil => simpa [regfileNS, regfile] using (regfile_unsel post)
  | cons v rest ih =>
    show regfile (v :: (rest ++ a :: post)) (rest.length + 1) = _
    rw [regfile, ih, regfileNS]
    simp [List.append_assoc]

/-- **The SEL step, at the level of the encoding.** Moving the selection from `b` to `a` turns
`0 aaa 00 bbb` into `00 aaa 0 bbb`: the marker moves left by one register and both values are
unchanged. -/
theorem regfile_sel_step (pre : List ℕ) (a b : ℕ) (post : List ℕ) :
    regfile (pre ++ a :: b :: post) (pre.length + 1)
        = regfileNS pre ++ ((0 :: regCells a) ++ (0 :: 0 :: regCells b)) ++ regfileNS post
  ∧ regfile (pre ++ a :: b :: post) pre.length
        = regfileNS pre ++ ((0 :: 0 :: regCells a) ++ (0 :: regCells b)) ++ regfileNS post := by
  constructor
  · have h : pre ++ a :: b :: post = (pre ++ [a]) ++ b :: post := by simp
    have hl : (pre ++ [a]).length = pre.length + 1 := by simp
    rw [h, ← hl, regfile_split (pre ++ [a]) b post, regfileNS_append]
    simp [regfileNS, List.append_assoc]
  · rw [regfile_split pre a (b :: post)]
    simp [regfileNS, List.append_assoc]

/-- **The two flips, as a rewrite of the register file.** Setting the marker's first cell to 1
and the following run's first cell to 0 moves the selection one register left. This is
`regfile_sel_step` performed by `List.set`, which is the form the machine produces. -/
theorem regfile_sel_flip (blk : List ℕ) (u a : ℕ) (post : List ℕ) :
    ((regfile (blk ++ u :: a :: post) (blk.length + 1)).set
        ((regfileNS blk).length + (u + 2)) 1).set ((regfileNS blk).length + 1) 0
      = regfile (blk ++ u :: a :: post) blk.length := by
  obtain ⟨h1, h2⟩ := regfile_sel_step blk u a post
  rw [h1, h2]
  have hAM : (regfileNS blk).length + (u + 2)
      < (regfileNS blk ++ (0 :: regCells u ++ 0 :: 0 :: regCells a)).length := by
    simp [regCells]; omega
  rw [set_append_lt _ _ _ _ hAM, set_append_lt _ _ _ _ (by simpa using hAM)]
  congr 1
  rw [set_append_add, set_append_add]
  congr 1
  -- 0 1^(u+1) 0 0 1^(a+1)  ↦  0 0 1^(u+1) 0 1^(a+1)
  rw [show u + 2 = ((0 : Fin 2) :: regCells u).length + 0 by simp [regCells],
    set_append_add ((0 : Fin 2) :: regCells u) (0 :: 0 :: regCells a) 0 1,
    set_append_lt _ _ 1 0 (by simp [regCells])]
  simp only [regCells, List.replicate_succ, List.set_cons_succ, List.set_cons_zero,
    List.cons_append, List.append_assoc]
  rw [replicate_append_cons]

/-- **The `INC` step, as a rewrite of the register file.** Writing a 1 into the *second* cell of
the `00` lengthens the selected register's run by one and removes the marker — the register is
incremented and the selection is cleared, which is what `INC` is specified to do. -/
theorem regfile_inc_flip (pre : List ℕ) (a : ℕ) (post : List ℕ) :
    (regfile (pre ++ a :: post) pre.length).set ((regfileNS pre).length + 1) 1
      = regfileNS (pre ++ (a + 1) :: post) := by
  rw [regfile_split pre a post, List.append_assoc, set_append_add, regfileNS_append]
  congr 1

/-- The file with nothing selected has the length of its registers. -/
theorem regfile_head_zero_ns (blk : List ℕ) (tail : List (Fin 2)) :
    (regfileNS blk ++ (0 : Fin 2) :: tail).getD 0 default = 0 := by
  cases blk with
  | nil => simp [regfileNS]
  | cons v rest => simp [regfileNS]

/-- **What `1.decnz.b` does to the register file.** Blanking the file's second cell — the first
cell of the first register's run — leaves the window `shift_block` expects: two blanks, then the
remainder of that run, then the rest of the file. -/
theorem regfile_decnz_enter (v0 : ℕ) (tl : List ℕ) (a : ℕ) (post : List ℕ) :
    (regfile ((v0 :: tl) ++ a :: post) (v0 :: tl).length).set 1 0
      = 0 :: 0 :: (List.replicate v0 1
          ++ (regfileNS tl ++ 0 :: 0 :: (regCells a ++ regfileNS post))) := by
  rw [show (v0 :: tl).length = (v0 :: tl).length from rfl, regfile_split (v0 :: tl) a post]
  simp only [regfileNS, regCells, List.replicate_succ, List.cons_append, List.append_assoc,
    List.nil_append, List.set_cons_succ, List.set_cons_zero]

/-- **What `DECNZ`'s shift does to the register file.** After `1.decnz.b` has blanked the first
cell and `shift_block` has run, the file at its old position reads

    0 :: regfileNS regs

— one extra blank, then the same registers with no selection. The blank is absorbed into the
gap, so the whole operation is `tape X z regs sel ↦ tape X (z+1) regs regs.length`: the register
values are untouched and the pointer has gained exactly one cell of room.

This is the identity that makes Wade's two design decisions one fact. The instruction pointer
grows as the program descends its decision tree; `DECNZ` is what pays for it. -/
theorem shifted_file (v0 : ℕ) (tl : List ℕ) (a : ℕ) (post : List ℕ) :
    (0 : Fin 2) :: 0 :: (List.replicate v0 1
        ++ (1 :: (regfileNS tl ++ 0 :: (regCells a ++ regfileNS post))))
      = 0 :: regfileNS ((v0 :: tl) ++ a :: post) := by
  have hNS : regfileNS ((v0 :: tl) ++ a :: post)
      = (0 : Fin 2) :: (regCells v0 ++ (regfileNS tl ++ (0 :: regCells a ++ regfileNS post))) := by
    rw [List.cons_append, regfileNS, regfileNS_append]
    simp [regfileNS, List.append_assoc]
  rw [hNS]
  congr 1
  simp only [regCells, List.append_assoc, List.cons_append, List.nil_append,
    replicate_append_cons, List.replicate_succ]

/-- The register file after `REG BLOCK 2` has slid left: each register's separator has moved
from in front of it to behind it. Same length, same values, one cell earlier. -/
def regfileSL : List ℕ → List (Fin 2)
  | [] => []
  | r :: rest => (regCells r ++ [0]) ++ regfileSL rest

@[simp] theorem regfileNS_length_cons (r : ℕ) (rest : List ℕ) :
    (regfileNS (r :: rest)).length = r + 2 + (regfileNS rest).length := by
  simp [regfileNS, regCells]
  omega

@[simp] theorem regfileSL_length (post : List ℕ) :
    (regfileSL post).length = (regfileNS post).length := by
  induction post with
  | nil => rfl
  | cons r rest ih => simp [regfileSL, regfileNS, ih]; omega

/-- Sliding a block left is the same as moving one blank from its front to its back. -/
theorem regfileSL_cons_zero (post : List ℕ) :
    (0 : Fin 2) :: regfileSL post = regfileNS post ++ [0] := by
  induction post with
  | nil => rfl
  | cons r rest ih =>
    simp only [regfileSL, regfileNS, List.cons_append, List.append_assoc, List.nil_append]
    rw [ih]

/-- **The `DECNZ` step, as a rewrite of the register file.** The selected register has lost its
last cell and everything after it has slid left; the result is the file for the decremented
registers, with nothing selected, followed by one blank.

That trailing blank is the cell the file gave up — it is why the gap grows and the instruction
pointer gains room. `tapeAt_append_blanks` discards it, so the two tapes are equal. -/
theorem regfile_decnz_flip (pre : List ℕ) (a : ℕ) (post : List ℕ) (ha : 1 ≤ a) :
    regfileNS pre ++ ((0 : Fin 2) :: (List.replicate a 1 ++ [0])) ++ regfileSL post
      = regfileNS (pre ++ (a - 1) :: post) ++ [0] := by
  have hc : regCells (a - 1) = List.replicate a 1 := by
    rw [regCells, show a - 1 + 1 = a by omega]
  rw [regfileNS_append, regfileNS, hc]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [regfileSL_cons_zero post]

/-- Both sides of the SEL step have the same length, so the rest of the tape does not move. -/
theorem regfile_sel_step_length (pre : List ℕ) (a b : ℕ) (post : List ℕ) :
    (regfile (pre ++ a :: b :: post) (pre.length + 1)).length
      = (regfile (pre ++ a :: b :: post) pre.length).length := by
  obtain ⟨h1, h2⟩ := regfile_sel_step pre a b post
  rw [h1, h2]
  simp
  omega

/-- Inside a register's run of ones. -/
theorem getD_block_one (m i : ℕ) (tail : List (Fin 2)) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    ((0 : Fin 2) :: (List.replicate m 1 ++ tail)).getD i default = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos (by omega)]
  rfl

/-- Past a register's run: the block's separator and everything after it. -/
theorem getD_block_shift (m i : ℕ) (tail : List (Fin 2)) :
    ((0 : Fin 2) :: (List.replicate m 1 ++ tail)).getD (m + 1 + i) default
      = tail.getD i default := by
  rw [show m + 1 + i = (m + i) + 1 by omega, List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), List.length_replicate]
  simp [List.getD_eq_getElem?_getD]

section BlockScan

variable {n : ℕ} (M : Machine n 2) (qc qd qe : Fin n)
  (hc1 : M qc 1 = some (qc, ⟨Dir.right, 1⟩))
  (hc0 : M qc 0 = some (qd, ⟨Dir.right, 0⟩))
  (hd1 : M qd 1 = some (qc, ⟨Dir.right, 1⟩))
  (hd0 : M qd 0 = some (qe, ⟨Dir.left, 0⟩))

include hc1 hc0 hd1 in
/-- **The outward walk, shared by every register operation.** From one cell inside the first
register's run, the scan crosses every register of `REG BLOCK 1` and stops in `qd` on the
*second* cell of the `00`. `SEL`, `INC` and `DECNZ` all reach this configuration and diverge
only in the step they take from it.

The `+ 2` is real, not slack: `1.x.b` crosses the file's leading separator *and* the first cell
of the first run before handing over, so the scan starts one cell inside that run — and the same
holds after every register, which is why the induction goes through unchanged. -/
theorem scan_block_qd (rest : List (Fin 2)) :
    ∀ (pre : List ℕ) (l : List (Fin 2)) (F : ℕ), pre ≠ [] →
      l.drop F = regfileNS pre ++ 0 :: 0 :: rest →
      F + (regfileNS pre).length + 2 ≤ l.length →
      ReachesM M ⟨qc, tapeAt l (F + 2)⟩ ⟨qd, tapeAt l (F + (regfileNS pre).length + 1)⟩ := by
  intro pre
  induction pre with
  | nil => intro _ _ h; exact absurd rfl h
  | cons v tl ih =>
    intro l F _ hdrop hlen
    set tail : List (Fin 2) := regfileNS tl ++ 0 :: 0 :: rest with htail
    have hshape : ∀ i, l.getD (F + i) default
        = ((0 : Fin 2) :: (List.replicate (v + 1) 1 ++ tail)).getD i default := by
      intro i
      rw [← getD_drop_add, hdrop]
      congr 1
      simp [regfileNS, regCells, htail, List.append_assoc]
    have hNSlen : (regfileNS (v :: tl)).length = v + 2 + (regfileNS tl).length := by
      simp [regfileNS, regCells]; omega
    have hrun : ∀ j, F + 2 ≤ j → j < F + 2 + v → l.getD j default = 1 := by
      intro j hj hj'
      obtain ⟨i, rfl⟩ : ∃ i, j = F + i := ⟨j - F, by omega⟩
      rw [hshape i]
      exact getD_block_one (v + 1) i tail (by omega) (by omega)
    have hsep : l.getD (F + 2 + v) default = 0 := by
      rw [show F + 2 + v = F + (v + 1 + 1 + 0) by omega, hshape, getD_block_shift]
      cases tl with
      | nil => simp [htail, regfileNS]
      | cons w tl' => simp [htail, regfileNS, regCells]
    cases tl with
    | nil =>
      have := scan_to_double M qc qd hc1 hc0 l (F + 2) v
        (by rw [hNSlen] at hlen; simp [regfileNS] at hlen ⊢; omega) hrun hsep
      refine this.cast M ?_
      congr 2
      rw [hNSlen]
      simp [regfileNS]
      omega
    | cons w tl' =>
      have hnext : l.getD (F + 2 + v + 1) default = 1 := by
        rw [show F + 2 + v + 1 = F + (v + 1 + 1 + 1) by omega, hshape, getD_block_shift, htail,
          show regfileNS (w :: tl') ++ 0 :: 0 :: rest
              = (0 : Fin 2) :: (List.replicate (w + 1) 1 ++ (regfileNS tl' ++ 0 :: 0 :: rest)) by
            simp [regfileNS, regCells, List.append_assoc]]
        exact getD_block_one (w + 1) 1 _ (by omega) (by omega)
      have h1 := scan_one_register M qc qd hc1 hc0 hd1 l (F + 2) v
        (by rw [hNSlen] at hlen; omega) hrun hsep hnext
      have hdrop' : l.drop (F + (v + 2)) = regfileNS (w :: tl') ++ 0 :: 0 :: rest := by
        have hd2 : l.drop (F + (v + 2)) = (l.drop F).drop (v + 2) := by rw [List.drop_drop]
        rw [hd2, hdrop]
        simp [regfileNS, regCells, List.append_assoc]
      have h2 := ih l (F + (v + 2)) (by simp) hdrop' (by rw [hNSlen] at hlen; omega)
      refine ((h1.cast M (by congr 2; omega)).trans M h2).cast M ?_
      congr 2
      rw [hNSlen]
      omega

include hc1 hc0 hd1 hd0 in
/-- `SEL`'s form: one more step turns back onto the marker's first cell. -/
theorem scan_block (rest : List (Fin 2)) (pre : List ℕ) (l : List (Fin 2)) (F : ℕ)
    (hpre : pre ≠ []) (hdrop : l.drop F = regfileNS pre ++ 0 :: 0 :: rest)
    (hlen : F + (regfileNS pre).length + 2 ≤ l.length) :
    ReachesM M ⟨qc, tapeAt l (F + 2)⟩ ⟨qe, tapeAt l (F + (regfileNS pre).length)⟩ := by
  have hmark : l.getD (F + (regfileNS pre).length + 1) default = 0 := by
    rw [show F + (regfileNS pre).length + 1 = F + ((regfileNS pre).length + 1) by omega,
      ← getD_drop_add, hdrop,
      show (regfileNS pre).length + 1 = (regfileNS pre).length + 1 from rfl, getD_append_add]
    simp
  have h1 := scan_block_qd M qc qd hc1 hc0 hd1 rest pre l F hpre hdrop hlen
  have h2 := step_same_left M qd qe l (F + (regfileNS pre).length + 1) (by omega) (by omega)
    (by rw [hmark]; exact hd0)
  simpa using h1.trans M h2

end BlockScan

/-! ### The two flips

At the marker, `1.sel.e` writes a `1` — lengthening the run to its left — and hands to
`1.sel.f`, which walks back over that run to its separator and turns around. `1.sel.e` then
writes a `0` over the run's first cell, which recreates `00` one register earlier, and heads
home. The register keeps its value: a cell at the front for a cell at the back.

This is `regfile_sel_step` happening on the tape.
-/

section Flips

variable {n : ℕ} (M : Machine n 2) (qe qf qh : Fin n)
  (he0 : M qe 0 = some (qf, ⟨Dir.left, 1⟩))
  (he1 : M qe 1 = some (qh, ⟨Dir.left, 0⟩))
  (hf1 : M qf 1 = some (qf, ⟨Dir.left, 1⟩))
  (hf0 : M qf 0 = some (qe, ⟨Dir.right, 0⟩))

include he0 he1 hf1 hf0 in
/-- **The turn-around of `SEL`.** From the marker's first cell at `p`, over a run of `u + 1`
ones ending at `p - 1`, the machine sets `p` to 1, sets `p - (u+1)` to 0, and leaves for home
from the separator at `p - (u+2)`. -/
theorem sel_flips (l : List (Fin 2)) (p u : ℕ) (hp : p < l.length) (hu : u + 2 ≤ p)
    (hmark : l.getD p default = 0)
    (hrun : ∀ j, p - (u + 1) ≤ j → j < p → l.getD j default = 1)
    (hsep : l.getD (p - (u + 2)) default = 0) :
    ReachesM M ⟨qe, tapeAt l p⟩
      ⟨qh, tapeAt ((l.set p 1).set (p - (u + 1)) 0) (p - (u + 2))⟩ := by
  have hlen1 : (l.set p 1).length = l.length := by simp
  -- write the 1 into the marker and step left onto the run
  have h1 := step_write_left M qe qf l p hp (by omega) 1 (by rw [hmark]; exact he0)
  -- walk back over the run
  have hcell : ∀ j, p - (u + 2) < j → j ≤ p - 1 → (l.set p 1).getD j default = 1 := by
    intro j hj hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
    rw [← List.getD_eq_getElem?_getD]
    exact hrun j (by omega) (by omega)
  have h2 := scan_left M qf (l.set p 1) (u + 1) (p - 1) (by omega) (by omega)
    (fun j hj hj' => by rw [hcell j (by omega) hj']; exact hf1)
  -- at the separator, turn around
  have hsep' : (l.set p 1).getD (p - (u + 2)) default = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hsep
  have h3 := step_same_right M qf qe (l.set p 1) (p - (u + 2)) (by omega)
    (by rw [hsep']; exact hf0)
  -- write the 0 over the run's first cell and leave
  have hfirst : (l.set p 1).getD (p - (u + 2) + 1) default = 1 := by
    rw [hcell (p - (u + 2) + 1) (by omega) (by omega)]
  have h4 := step_write_left M qe qh (l.set p 1) (p - (u + 2) + 1) (by omega) (by omega) 0
    (by rw [hfirst]; exact he1)
  have e1 : p - 1 - (u + 1) = p - (u + 2) := by omega
  have e2 : p - (u + 2) + 1 = p - (u + 1) := by omega
  rw [e1] at h2
  rw [e2] at h3 h4
  rw [show p - (u + 1) - 1 = p - (u + 2) by omega] at h4
  exact ((h1.trans M h2).trans M h3).trans M h4

end Flips

/-- The tape after `1.decnz.b`, in the shape `shift_block` expects. -/
theorem tape_decnz_enter (ip : List (Fin 2)) (z : ℕ) (v0 : ℕ) (tl : List ℕ) (a : ℕ)
    (post : List ℕ) (hz : 1 ≤ z) :
    (tape (ip ++ [1]) (z - 1) ((v0 :: tl) ++ a :: post) (v0 :: tl).length).set
        (1 + ip.length + z + 1) 0
      = (1 :: (((ip ++ [1]) ++ List.replicate (z - 1) 0) ++ [0, 0]))
          ++ (List.replicate v0 1
              ++ (regfileNS tl ++ 0 :: 0 :: (regCells a ++ regfileNS post))) := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  rw [tape_eq_tapeR,
    show 1 + ip.length + z + 1 = 1 + (ip ++ [1]).length + (z - 1) + 1 by rw [hIP]; omega,
    tapeR_set, regfile_decnz_enter, tapeR_split_two]

/-- The tape after the shift: the same registers, nothing selected, and one more cell of gap. -/
theorem tape_decnz_shifted (ip : List (Fin 2)) (z : ℕ) (v0 : ℕ) (tl : List ℕ) (a : ℕ)
    (post : List ℕ) (hz : 1 ≤ z) :
    (1 :: (((ip ++ [1]) ++ List.replicate (z - 1) 0) ++ [(0 : Fin 2), 0]))
        ++ (List.replicate v0 1
            ++ (1 :: (regfileNS tl ++ 0 :: (regCells a ++ regfileNS post))))
      = tape (ip ++ [1]) z ((v0 :: tl) ++ a :: post) ((v0 :: tl) ++ a :: post).length := by
  rw [← tapeR_split_two, shifted_file, tape_eq_tapeR, regfile_unsel, tapeR_cons_zero _ _ _ hz]

/-- The padded tape after the decrement, split at `REG BLOCK 2` — the shape `shift_left_block`
works in. The selected register has lost its last cell, so what follows it is `1^a ++ [0]`. -/
theorem tapeP_decnz_split (X : List (Fin 2)) (z : ℕ) (pre : List ℕ) (a : ℕ) (post : List ℕ)
    (t : ℕ) :
    (tapeP X z (pre ++ a :: post) (pre ++ a :: post).length t).set
        (1 + X.length + z + ((regfileNS pre).length + (a + 1))) 0
      = (1 :: ((X ++ List.replicate z 0)
            ++ (regfileNS pre ++ (0 :: (List.replicate a 1 ++ [0])))))
          ++ (regfileNS post ++ List.replicate t 0) := by
  have hfile : regfile (pre ++ a :: post) (pre ++ a :: post).length
      = regfileNS pre ++ ((0 : Fin 2) :: (regCells a ++ regfileNS post)) := by
    rw [regfile_unsel, regfileNS_append]
    simp [regfileNS, List.append_assoc]
  have hset : (regfile (pre ++ a :: post) (pre ++ a :: post).length).set
      ((regfileNS pre).length + (a + 1)) 0
      = regfileNS pre ++ ((0 : Fin 2) :: (List.replicate a 1 ++ [0]) ++ regfileNS post) := by
    rw [hfile, show (regfileNS pre).length + (a + 1) = (regfileNS pre).length + (a + 1) from rfl,
      set_append_add, List.set_cons_succ,
      set_append_lt _ _ _ _ (by simp [regCells]), regCells, set_replicate_last]
    simp [List.append_assoc]
  have hRlen : (regfile (pre ++ a :: post) (pre ++ a :: post).length).length
      = (regfileNS pre).length + (a + 2) + (regfileNS post).length := by
    rw [hfile]; simp [regCells]; omega
  rw [tapeP, set_append_lt _ _ _ _ (by rw [tape_length, hRlen]; omega),
    tape_eq_tapeR, tapeR_set, hset]
  simp [tapeR, List.append_assoc]

/-- After `REG BLOCK 2` has slid left, the padded tape is the file for the *decremented*
registers, with one more blank than it started with. This is `regfile_decnz_flip` on the tape:
the cell the file gave up is the cell the gap gains. -/
theorem tapeP_decnz_done (X : List (Fin 2)) (z : ℕ) (pre : List ℕ) (a : ℕ) (post : List ℕ)
    (t : ℕ) (ha : 1 ≤ a) :
    (1 :: ((X ++ List.replicate z 0)
          ++ (regfileNS pre ++ (0 :: (List.replicate a 1 ++ [0])))))
        ++ (regfileSL post ++ List.replicate t 0)
      = tapeP X z (pre ++ (a - 1) :: post) (pre ++ (a - 1) :: post).length (t + 1) := by
  have h := regfile_decnz_flip pre a post ha
  have hf : (regfileNS pre ++ ((0 : Fin 2) :: (List.replicate a 1 ++ [0])))
        ++ (regfileSL post ++ List.replicate t 0)
      = regfileNS (pre ++ (a - 1) :: post) ++ ([0] ++ List.replicate t 0) := by
    rw [← List.append_assoc, h, List.append_assoc]
  rw [tapeP, tape_eq_tapeR, regfile_unsel, tapeR,
    show List.replicate (t + 1) (0 : Fin 2) = [0] ++ List.replicate t 0 by
      simp [List.replicate_succ]]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hf ⊢
  rw [hf]

/-- **`SEL` from nothing selected.** The padding past the file plays the part of the `00`: flipping
the last register's trailing separator to `1` and the first cell of its run to `0` selects it, and
the padding shrinks by one. This is `regfile_sel_flip` with `a :: post` replaced by two blanks. -/
theorem regfile_sel_first (blk : List ℕ) (u : ℕ) :
    ((regfileNS (blk ++ [u]) ++ [(0 : Fin 2), 0]).set ((regfileNS blk).length + (u + 2)) 1).set
        ((regfileNS blk).length + 1) 0
      = regfile (blk ++ [u]) blk.length ++ [0] := by
  rw [regfileNS_append, regfile_split blk u []]
  simp only [regfileNS, regCells, List.append_nil, List.append_assoc, List.cons_append,
    List.nil_append, List.replicate_succ]
  rw [set_append_add, set_append_add]
  simp only [List.set_cons_succ, List.set_cons_zero]
  congr 2
  have h := set_append_add (List.replicate u (1 : Fin 2)) [0, 0] 0
  simp only [List.length_replicate, Nat.add_zero, List.set_cons_zero] at h
  rw [h, show List.replicate u (1 : Fin 2) ++ [1, 0] = (List.replicate u 1 ++ [1]) ++ [0] by simp,
    ← List.replicate_succ', List.replicate_succ]
  simp

/-! ### The shift of `DECNZ`

`DECNZ` is the only operation that moves the register file, and it is what pays for the
instruction pointer's growth: `REG BLOCK 1` slides one cell right, so the gap gains a cell.

The mechanism, from the state table: crossing a register, the separator after it is overwritten
with a `1` — lengthening that register — and the first cell of the *next* register is overwritten
with a `0`, becoming the new separator. Each register keeps its value and moves one cell right.
On the window this is

```
1^v ++ regfileNS tl ++ [0,0]   ↦   1^v ++ 1 :: regfileNS tl ++ [0]
```

one blank moving from the far end to the front, which is the shift.
-/

section ShiftBlock

variable {n : ℕ} (M : Machine n 2) (qc qd qe : Fin n)
  (hc1 : M qc 1 = some (qc, ⟨Dir.right, 1⟩))
  (hc0 : M qc 0 = some (qd, ⟨Dir.right, 1⟩))
  (hd1 : M qd 1 = some (qc, ⟨Dir.right, 0⟩))
  (hd0 : M qd 0 = some (qe, ⟨Dir.right, 0⟩))

include hc1 hc0 hd1 in
/-- One register slid right: its separator becomes a `1`, the next register's first cell becomes
the new separator. -/
theorem shift_one_register (l : List (Fin 2)) (i m : ℕ) (hlen : i + m + 2 ≤ l.length)
    (hrun : ∀ j, i ≤ j → j < i + m → l.getD j default = 1)
    (hsep : l.getD (i + m) default = 0)
    (hnext : l.getD (i + m + 1) default = 1) :
    ReachesM M ⟨qc, tapeAt l i⟩
      ⟨qc, tapeAt ((l.set (i + m) 1).set (i + m + 1) 0) (i + m + 2)⟩ := by
  have h1 := scan_right M qc l m i (by omega)
    (fun j hj hj' => by rw [hrun j hj hj']; exact hc1)
  have h2 := step_write_right M qc qd l (i + m) (by omega) 1 (by rw [hsep]; exact hc0)
  have hnext' : (l.set (i + m) 1).getD (i + m + 1) default = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hnext
  have h3 := step_write_right M qd qc (l.set (i + m) 1) (i + m + 1) (by simpa using (by omega : i + m + 1 < l.length))
    0 (by rw [hnext']; exact hd1)
  exact (h1.trans M h2).trans M h3

include hc1 hc0 hd0 in
/-- The last register of the block: the marker's first cell becomes a `1`, and the machine
passes over the second into the decrement phase. -/
theorem shift_to_marker (l : List (Fin 2)) (i m : ℕ) (hlen : i + m + 2 ≤ l.length)
    (hrun : ∀ j, i ≤ j → j < i + m → l.getD j default = 1)
    (hsep : l.getD (i + m) default = 0)
    (hmark : l.getD (i + m + 1) default = 0) :
    ReachesM M ⟨qc, tapeAt l i⟩ ⟨qe, tapeAt (l.set (i + m) 1) (i + m + 2)⟩ := by
  have h1 := scan_right M qc l m i (by omega)
    (fun j hj hj' => by rw [hrun j hj hj']; exact hc1)
  have h2 := step_write_right M qc qd l (i + m) (by omega) 1 (by rw [hsep]; exact hc0)
  have hmark' : (l.set (i + m) 1).getD (i + m + 1) default = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hmark
  have h3 := step_same_right M qd qe (l.set (i + m) 1) (i + m + 1)
    (by simpa using (by omega : i + m + 1 < l.length)) (by rw [hmark']; exact hd0)
  exact (h1.trans M h2).trans M h3

include hc1 hc0 hd1 hd0 in
/-- **The whole block slides right.** Written on the window, with `P` everything to the left:

```
P ++ 1^v ++ regfileNS tl ++ [0,0]   ↦   P ++ 1^v ++ 1 :: regfileNS tl ++ [0]
```

The head starts on the current register's remaining run and ends just past the marker, ready for
the decrement. The induction carries `v` and `tl` separately because the register being crossed
has already lost its first cell to `1.decnz.b`, which is exactly what makes every step of the
loop look the same. -/
theorem shift_block (rest : List (Fin 2)) :
    ∀ (tl : List ℕ) (v : ℕ) (P : List (Fin 2)),
      ReachesM M
        ⟨qc, tapeAt (P ++ (List.replicate v 1 ++ (regfileNS tl ++ 0 :: 0 :: rest))) P.length⟩
        ⟨qe, tapeAt (P ++ (List.replicate v 1 ++ (1 :: (regfileNS tl ++ 0 :: rest))))
          (P.length + v + (regfileNS tl).length + 2)⟩ := by
  intro tl
  induction tl with
  | nil =>
    intro v P
    have hrun : ∀ j, P.length ≤ j → j < P.length + v →
        (P ++ (List.replicate v 1 ++ (regfileNS ([] : List ℕ) ++ 0 :: 0 :: rest))).getD j default
          = 1 := by
      intro j hj hj'
      obtain ⟨i, rfl⟩ : ∃ i, j = P.length + i := ⟨j - P.length, by omega⟩
      exact getD_window_lt P v 1 _ i (by omega)
    have hsep : (P ++ (List.replicate v 1
        ++ (regfileNS ([] : List ℕ) ++ 0 :: 0 :: rest))).getD (P.length + v) default = 0 := by
      have h := getD_window P v (1 : Fin 2) (regfileNS ([] : List ℕ) ++ 0 :: 0 :: rest) 0
      simp only [Nat.add_zero] at h
      rw [h]; simp [regfileNS]
    have hmark : (P ++ (List.replicate v 1
        ++ (regfileNS ([] : List ℕ) ++ 0 :: 0 :: rest))).getD (P.length + v + 1) default = 0 := by
      rw [getD_window P v (1 : Fin 2) (regfileNS ([] : List ℕ) ++ 0 :: 0 :: rest) 1]
      simp [regfileNS]
    have h := shift_to_marker M qc qd qe hc1 hc0 hd0 _ P.length v
      (by simp [regfileNS]; omega) hrun hsep hmark
    have hset : (P ++ (List.replicate v 1
        ++ (regfileNS ([] : List ℕ) ++ 0 :: 0 :: rest))).set (P.length + v) 1
        = P ++ (List.replicate v 1 ++ (1 :: (regfileNS ([] : List ℕ) ++ 0 :: rest))) := by
      have e := set_window P v (1 : Fin 2) (regfileNS ([] : List ℕ) ++ 0 :: 0 :: rest) 0 1
      simp only [Nat.add_zero] at e
      rw [e]
      simp [regfileNS]
    rw [hset] at h
    exact h.cast M (by congr 2)
  | cons w tl' ih =>
    intro v P
    have hNS : regfileNS (w :: tl')
        = (0 : Fin 2) :: (List.replicate (w + 1) 1 ++ regfileNS tl') := by
      simp [regfileNS, regCells]
    have hrun : ∀ j, P.length ≤ j → j < P.length + v →
        (P ++ (List.replicate v 1 ++ (regfileNS (w :: tl') ++ 0 :: 0 :: rest))).getD j default
          = 1 := by
      intro j hj hj'
      obtain ⟨i, rfl⟩ : ∃ i, j = P.length + i := ⟨j - P.length, by omega⟩
      exact getD_window_lt P v 1 _ i (by omega)
    have hsep : (P ++ (List.replicate v 1
        ++ (regfileNS (w :: tl') ++ 0 :: 0 :: rest))).getD (P.length + v) default = 0 := by
      have h := getD_window P v (1 : Fin 2) (regfileNS (w :: tl') ++ 0 :: 0 :: rest) 0
      simp only [Nat.add_zero] at h
      rw [h, hNS]; simp
    have hnext : (P ++ (List.replicate v 1
        ++ (regfileNS (w :: tl') ++ 0 :: 0 :: rest))).getD (P.length + v + 1) default = 1 := by
      rw [getD_window P v (1 : Fin 2) (regfileNS (w :: tl') ++ 0 :: 0 :: rest) 1, hNS]
      simp [List.replicate_succ]
    have h1 := shift_one_register M qc qd hc1 hc0 hd1 _ P.length v
      (by simp [hNS]; omega) hrun hsep hnext
    have hstep : ((P ++ (List.replicate v 1 ++ (regfileNS (w :: tl') ++ 0 :: 0 :: rest))).set
          (P.length + v) 1).set (P.length + v + 1) 0
        = (P ++ (List.replicate v 1 ++ [1, 0]))
            ++ (List.replicate w 1 ++ (regfileNS tl' ++ 0 :: 0 :: rest)) := by
      have e1 := set_window P v (1 : Fin 2) (regfileNS (w :: tl') ++ 0 :: 0 :: rest) 0 1
      simp only [Nat.add_zero] at e1
      rw [e1, set_window P v (1 : Fin 2) ((regfileNS (w :: tl') ++ 0 :: 0 :: rest).set 0 1) 1 0,
        hNS]
      simp [List.append_assoc, List.replicate_succ]
    rw [hstep] at h1
    have h2 := ih w (P ++ (List.replicate v 1 ++ [1, 0]))
    have hPl : (P ++ (List.replicate v 1 ++ [(1 : Fin 2), 0])).length = P.length + v + 2 := by
      simp
      omega
    rw [hPl] at h2
    refine (h1.trans M h2).cast M ?_
    congr 2
    · simp only [hNS, List.append_assoc, List.cons_append, List.nil_append,
        replicate_append_cons, List.replicate_succ]
    · simp [hNS]
      omega

end ShiftBlock

/-! ### The zero test

Past the marker the machine is on the selected register's run. It crosses the run, turns back
at the separator, and steps once more left. What it finds there decides everything: a `1` means
the run had at least two cells, so the register is non-zero and its last cell is erased — the
decrement; a `0` means the run was a single cell, the register is zero, and the machine takes
the *alternate* return `2.ret2`, which breaks one extra level. That extra level is what makes a
failing `decnz` an `if` as well as a decrement.
-/

section ZeroTest

variable {n : ℕ} (M : Machine n 2) (qe qf qg qh qi qsel qr1 qr2 : Fin n)
  (he1 : M qe 1 = some (qe, ⟨Dir.right, 1⟩))
  (he0 : M qe 0 = some (qf, ⟨Dir.left, 0⟩))
  (hf1 : M qf 1 = some (qg, ⟨Dir.left, 1⟩))
  (hg0 : M qg 0 = some (qr2, ⟨Dir.left, 0⟩))
  (hg1 : M qg 1 = some (qh, ⟨Dir.right, 1⟩))
  (hh1 : M qh 1 = some (qh, ⟨Dir.right, 0⟩))
  (hh0 : M qh 0 = some (qi, ⟨Dir.right, 1⟩))
  (hi1 : M qi 1 = some (qe, ⟨Dir.right, 1⟩))
  (hi0 : M qi 0 = some (qsel, ⟨Dir.left, 0⟩))
  (hsel1 : M qsel 1 = some (qr1, ⟨Dir.left, 0⟩))

include he1 he0 hf1 hg0 in
/-- **The register is zero.** Its run is a single cell, so the step below it finds the separator
and the machine leaves by the alternate return. Nothing on the tape changes. -/
theorem decnz_zero (l : List (Fin 2)) (p : ℕ) (hp : p + 1 < l.length) (hp2 : 2 ≤ p)
    (hrun : l.getD p default = 1) (hsep : l.getD (p + 1) default = 0)
    (hbelow : l.getD (p - 1) default = 0) :
    ReachesM M ⟨qe, tapeAt l p⟩ ⟨qr2, tapeAt l (p - 2)⟩ := by
  have s1 := step_same_right M qe qe l p (by omega) (by rw [hrun]; exact he1)
  have s2 := step_same_left M qe qf l (p + 1) hp (by omega) (by rw [hsep]; exact he0)
  simp only [Nat.add_sub_cancel] at s2
  have s3 := step_same_left M qf qg l p (by omega) (by omega) (by rw [hrun]; exact hf1)
  have s4 := step_same_left M qg qr2 l (p - 1) (by omega) (by omega)
    (by rw [hbelow]; exact hg0)
  refine (((s1.trans M s2).trans M s3).trans M s4).cast M ?_
  congr 2

include he1 he0 hf1 hg1 hh1 in
/-- **The register is non-zero.** Its last cell is erased — the decrement — and the machine
carries on to shift what follows. -/
theorem decnz_pos (l : List (Fin 2)) (p a : ℕ) (hp : p + a + 1 < l.length)
    (hrun : ∀ j, p ≤ j → j < p + a + 1 → l.getD j default = 1)
    (hsep : l.getD (p + a + 1) default = 0) (ha : 1 ≤ a) :
    ReachesM M ⟨qe, tapeAt l p⟩ ⟨qh, tapeAt (l.set (p + a) 0) (p + a + 1)⟩ := by
  have s1 := scan_right M qe l (a + 1) p (by omega)
    (fun j hj hj' => by rw [hrun j hj (by omega)]; exact he1)
  have s2 := step_same_left M qe qf l (p + a + 1) hp (by omega) (by rw [hsep]; exact he0)
  simp only [Nat.add_sub_cancel] at s2
  have s3 := step_same_left M qf qg l (p + a) (by omega) (by omega)
    (by rw [hrun (p + a) (by omega) (by omega)]; exact hf1)
  have s4 := step_same_right M qg qh l (p + a - 1) (by omega)
    (by rw [hrun (p + a - 1) (by omega) (by omega)]; exact hg1)
  have s5 := step_write_right M qh qh l (p + a) (by omega) 0
    (by rw [hrun (p + a) (by omega) (by omega)]; exact hh1)
  have e : p + a - 1 + 1 = p + a := by omega
  rw [e] at s4
  have hstart : p + (a + 1) = p + a + 1 := by omega
  rw [hstart] at s1
  exact ((((s1.trans M s2).trans M s3).trans M s4).trans M s5)

include hh0 hi1 he1 he0 hf1 hg1 hh1 in
/-- **A register of `REG BLOCK 2` slides left.** Its separator is overwritten with a `1`,
extending it leftwards; the machine then finds its end and erases the last cell. The value is
unchanged and the register has moved one cell left — the opposite direction to `REG BLOCK 1`,
which is how the file closes up behind the decremented register.

The test in the middle cannot fail here: the register was just extended, so its run has at least
two cells whatever its value. -/
theorem shift_left_one (l : List (Fin 2)) (s r : ℕ) (hs : s + r + 2 < l.length)
    (hsep : l.getD s default = 0)
    (hrun : ∀ j, s + 1 ≤ j → j < s + r + 2 → l.getD j default = 1)
    (hnext : l.getD (s + r + 2) default = 0) :
    ReachesM M ⟨qh, tapeAt l s⟩
      ⟨qh, tapeAt ((l.set s 1).set (s + r + 1) 0) (s + r + 2)⟩ := by
  -- after writing the 1, every cell of `[s, s+r+1]` is a 1
  have hcell : ∀ j, s ≤ j → j < s + r + 2 → (l.set s 1).getD j default = 1 := by
    intro j hj hj'
    by_cases h : j = s
    · subst h
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
        ← List.getD_eq_getElem?_getD]
      exact hrun j (by omega) hj'
  have hnext' : (l.set s 1).getD (s + r + 2) default = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hnext
  have hlen' : (l.set s 1).length = l.length := by simp
  have s1 := step_write_right M qh qi l s (by omega) 1 (by rw [hsep]; exact hh0)
  have s2 := step_same_right M qi qe (l.set s 1) (s + 1) (by omega)
    (by rw [hcell (s + 1) (by omega) (by omega)]; exact hi1)
  have s3 := scan_right M qe (l.set s 1) r (s + 2) (by omega)
    (fun j hj hj' => by rw [hcell j (by omega) (by omega)]; exact he1)
  rw [show s + 2 + r = s + r + 2 by omega] at s3
  have s4 := step_same_left M qe qf (l.set s 1) (s + r + 2) (by omega) (by omega)
    (by rw [hnext']; exact he0)
  rw [show s + r + 2 - 1 = s + r + 1 by omega] at s4
  have s5 := step_same_left M qf qg (l.set s 1) (s + r + 1) (by omega) (by omega)
    (by rw [hcell (s + r + 1) (by omega) (by omega)]; exact hf1)
  rw [show s + r + 1 - 1 = s + r by omega] at s5
  have s6 := step_same_right M qg qh (l.set s 1) (s + r) (by omega)
    (by rw [hcell (s + r) (by omega) (by omega)]; exact hg1)
  have s7 := step_write_right M qh qh (l.set s 1) (s + r + 1) (by omega) 0
    (by rw [hcell (s + r + 1) (by omega) (by omega)]; exact hh1)
  refine ((((((s1.trans M s2).trans M s3).trans M s4).trans M s5).trans M s6).trans M s7).cast M ?_
  congr 2

include hh0 hi1 he1 he0 hf1 hg1 hh1 in
/-- **`REG BLOCK 2` slides left, register by register.** Each one is extended over its separator
and then trimmed at the far end, so it keeps its value and moves one cell earlier — closing the
gap the decremented register left behind. -/
theorem shift_left_block (X : List (Fin 2)) (hX : X.getD 0 default = 0) (hXlen : 0 < X.length) :
    ∀ (post : List ℕ) (P : List (Fin 2)),
      ReachesM M ⟨qh, tapeAt (P ++ (regfileNS post ++ X)) P.length⟩
        ⟨qh, tapeAt (P ++ (regfileSL post ++ X)) (P.length + (regfileNS post).length)⟩ := by
  intro post
  induction post with
  | nil => intro P; simpa [regfileNS, regfileSL] using ReachesM.refl M _
  | cons r rest ih =>
    intro P
    have hwin : regfileNS (r :: rest) ++ X
        = (0 : Fin 2) :: (List.replicate (r + 1) 1 ++ (regfileNS rest ++ X)) := by
      simp [regfileNS, regCells, List.append_assoc]
    have hsep : (P ++ (regfileNS (r :: rest) ++ X)).getD P.length default = 0 := by
      rw [show P.length = P.length + 0 from rfl, getD_append_add, hwin]
      simp
    have hrun : ∀ j, P.length + 1 ≤ j → j < P.length + r + 2 →
        (P ++ (regfileNS (r :: rest) ++ X)).getD j default = 1 := by
      intro j hj hj'
      obtain ⟨i, rfl⟩ : ∃ i, j = P.length + i := ⟨j - P.length, by omega⟩
      rw [getD_append_add, hwin]
      exact getD_block_one (r + 1) i _ (by omega) (by omega)
    have hnext : (P ++ (regfileNS (r :: rest) ++ X)).getD (P.length + r + 2) default = 0 := by
      rw [show P.length + r + 2 = P.length + (r + 1 + 1 + 0) by omega, getD_append_add, hwin,
        getD_block_shift]
      cases rest with
      | nil => simpa [regfileNS] using hX
      | cons r' rest' => simp [regfileNS, regCells]
    have hlen : P.length + r + 2 < (P ++ (regfileNS (r :: rest) ++ X)).length := by
      simp only [List.length_append, regfileNS_length_cons]
      omega
    have h1 := shift_left_one M qe qf qg qh qi he1 he0 hf1 hg1 hh1 hh0 hi1 _ P.length r hlen
      hsep hrun hnext
    have hstep : ((P ++ (regfileNS (r :: rest) ++ X)).set P.length 1).set (P.length + r + 1) 0
        = (P ++ (regCells r ++ [0])) ++ (regfileNS rest ++ X) := by
      rw [hwin, show P.length = P.length + 0 from rfl, set_append_add]
      simp only [List.set_cons_zero]
      rw [show P.length + 0 + r + 1 = P.length + (r + 1) by omega, set_append_add,
        List.set_cons_succ, set_append_lt _ _ r 0 (by simp), set_replicate_last]
      simp [regCells, List.replicate_succ, List.append_assoc]
    rw [hstep] at h1
    have h2 := ih (P ++ (regCells r ++ [0]))
    have hPl : (P ++ (regCells r ++ [(0 : Fin 2)])).length = P.length + r + 2 := by
      simp [regCells]
      omega
    rw [hPl] at h2
    refine (h1.trans M h2).cast M ?_
    congr 2
    · simp [regfileSL, List.append_assoc]
    · simp [regfileNS, regCells]
      omega

include hh0 hi0 hsel1 in
/-- **The tail of `DECNZ`.** Past the last register the machine writes a 1 — extending a
register that is not there — finds blank tape beyond it, and hands to `1.sel`, whose
one-on-a-1 rule erases it again. Wade's comment calls this "using 1.sel to remove the register
we just added". The tape ends unchanged, which is why the file is exactly one cell shorter. -/
theorem decnz_tail (l : List (Fin 2)) (s : ℕ) (hs : s + 1 < l.length) (hs0 : 0 < s)
    (h0 : l.getD s default = 0) (h1 : l.getD (s + 1) default = 0) :
    ReachesM M ⟨qh, tapeAt l s⟩ ⟨qr1, tapeAt l (s - 1)⟩ := by
  have hnext : (l.set s 1).getD (s + 1) default = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact h1
  have hhere : (l.set s 1).getD s default = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    rfl
  have t1 := step_write_right M qh qi l s (by omega) 1 (by rw [h0]; exact hh0)
  have t2 := step_same_left M qi qsel (l.set s 1) (s + 1) (by simpa using hs) (by omega)
    (by rw [hnext]; exact hi0)
  simp only [Nat.add_sub_cancel] at t2
  have t3 := step_write_left M qsel qr1 (l.set s 1) s (by simpa using (by omega : s < l.length))
    (by omega) 0 (by rw [hhere]; exact hsel1)
  have hundo : (l.set s 1).set s 0 = l := by
    rw [List.set_set, show (0 : Fin 2) = l.getD s default by rw [h0]]
    exact set_getD_self l s (by omega)
  rw [hundo] at t3
  exact (t1.trans M t2).trans M t3

end ZeroTest

/-! ### The walk home

`2.ret1` mirrors the outward scan, leftward: `qa` crosses a run and hands over on a separator,
`qb` looks at the next cell. A one means another register; a *second* zero means the file is
behind us and the gap has begun, which hands over to `qz` (`2.ret1.2`). `qz` then crosses the
gap to the end-of-pointer mark, erases it, and enters `break.0`.

Two blanks in a row are what distinguishes "still in the register file" from "into the gap",
which is why the gap has to be at least two cells wide — the constraint Wade records as
"ZEROS is a run of at least 3 0s".
-/

section HomeWalk

variable {n : ℕ} (M : Machine n 2) (qa qb qz qbrk : Fin n)
  (ha1 : M qa 1 = some (qa, ⟨Dir.left, 1⟩))
  (ha0 : M qa 0 = some (qb, ⟨Dir.left, 0⟩))
  (hb1 : M qb 1 = some (qa, ⟨Dir.left, 1⟩))
  (hb0 : M qb 0 = some (qz, ⟨Dir.left, 0⟩))
  (hz0 : M qz 0 = some (qz, ⟨Dir.left, 0⟩))
  (hz1 : M qz 1 = some (qbrk, ⟨Dir.left, 0⟩))

include ha1 ha0 hb1 in
/-- One register crossed on the way home: the separator, then its run, landing on the next
separator — back in `qa`, ready for the next register. -/
theorem home_one_register (l : List (Fin 2)) (i v : ℕ) (hi : i < l.length) (hv : v + 2 ≤ i)
    (hsep : l.getD i default = 0)
    (hrun : ∀ j, i - (v + 1) ≤ j → j < i → l.getD j default = 1) :
    ReachesM M ⟨qa, tapeAt l i⟩ ⟨qa, tapeAt l (i - (v + 2))⟩ := by
  have h1 := step_same_left M qa qb l i hi (by omega) (by rw [hsep]; exact ha0)
  have h2 := step_same_left M qb qa l (i - 1) (by omega) (by omega)
    (by rw [hrun (i - 1) (by omega) (by omega)]; exact hb1)
  have h3 := scan_left M qa l v (i - 1 - 1) (by omega) (by omega)
    (fun j hj hj' => by rw [hrun j (by omega) (by omega)]; exact ha1)
  refine ((h1.trans M h2).trans M h3).cast M ?_
  congr 2
  omega

include ha0 hb0 in
/-- The file ends: a second blank hands over to the gap-crossing state. -/
theorem home_to_gap (l : List (Fin 2)) (i : ℕ) (hi : i < l.length) (h2 : 2 ≤ i)
    (hsep : l.getD i default = 0) (hgap : l.getD (i - 1) default = 0) :
    ReachesM M ⟨qa, tapeAt l i⟩ ⟨qz, tapeAt l (i - 2)⟩ := by
  have h1 := step_same_left M qa qb l i hi (by omega) (by rw [hsep]; exact ha0)
  have h2' := step_same_left M qb qz l (i - 1) (by omega) (by omega)
    (by rw [hgap]; exact hb0)
  refine (h1.trans M h2').cast M ?_
  congr 2

include hz0 hz1 in
/-- Cross the gap and erase the end-of-pointer mark, entering the break walk. The mark sits at
`i - g`, so the `1` written on the way out is removed here — which is why `breakIP` sees a
pointer that ends where it began. -/
theorem home_cross_gap (l : List (Fin 2)) (i g : ℕ) (hi : i < l.length) (hg : g + 1 ≤ i)
    (hgap : ∀ j, i - g < j → j ≤ i → l.getD j default = 0)
    (hmark : l.getD (i - g) default = 1) :
    ReachesM M ⟨qz, tapeAt l i⟩ ⟨qbrk, tapeAt (l.set (i - g) 0) (i - g - 1)⟩ := by
  have h1 := scan_left M qz l g i hi (by omega)
    (fun j hj hj' => by rw [hgap j hj hj']; exact hz0)
  have h2 := step_write_left M qz qbrk l (i - g) (by omega) (by omega) 0
    (by rw [hmark]; exact hz1)
  exact h1.trans M h2

include ha1 ha0 hb1 in
/-- **The homeward walk across the register file.** From the separator just past `blk`, the
machine crosses every register of `blk` and lands on the file's first separator.

The induction peels from the left but the walk runs right to left, so the recursive call comes
*first* and the step for the head register last — the mirror image of `scan_block`. -/
theorem home_block (tail : List (Fin 2)) :
    ∀ (blk : List ℕ) (l : List (Fin 2)) (F : ℕ),
      l.drop F = regfileNS blk ++ 0 :: tail →
      F + (regfileNS blk).length < l.length →
      ReachesM M ⟨qa, tapeAt l (F + (regfileNS blk).length)⟩ ⟨qa, tapeAt l F⟩ := by
  intro blk
  induction blk with
  | nil => intro l F _ _; simpa [regfileNS] using ReachesM.refl M _
  | cons v tl ih =>
    intro l F hdrop hlen
    set tail' : List (Fin 2) := regfileNS tl ++ 0 :: tail with htail'
    have hshape : ∀ i, l.getD (F + i) default
        = ((0 : Fin 2) :: (List.replicate (v + 1) 1 ++ tail')).getD i default := by
      intro i
      rw [← getD_drop_add, hdrop]
      congr 1
      simp [regfileNS, regCells, htail', List.append_assoc]
    have hNSlen : (regfileNS (v :: tl)).length = v + 2 + (regfileNS tl).length := by
      simp [regfileNS, regCells]; omega
    -- cross `tl` first: the walk runs right to left
    have hdrop' : l.drop (F + (v + 2)) = regfileNS tl ++ 0 :: tail := by
      have hd2 : l.drop (F + (v + 2)) = (l.drop F).drop (v + 2) := by rw [List.drop_drop]
      rw [hd2, hdrop]
      simp [regfileNS, regCells, List.append_assoc]
    have h1 := ih l (F + (v + 2)) hdrop' (by rw [hNSlen] at hlen; omega)
    -- then this register
    have hsep : l.getD (F + (v + 2)) default = 0 := by
      rw [show F + (v + 2) = F + (v + 1 + 1 + 0) by omega, hshape, getD_block_shift]
      cases tl with
      | nil => simp [htail', regfileNS]
      | cons w tl' => simp [htail', regfileNS, regCells]
    have hrun : ∀ j, F + (v + 2) - (v + 1) ≤ j → j < F + (v + 2) → l.getD j default = 1 := by
      intro j hj hj'
      obtain ⟨i, rfl⟩ : ∃ i, j = F + i := ⟨j - F, by omega⟩
      rw [hshape i]
      exact getD_block_one (v + 1) i tail' (by omega) (by omega)
    have h2 := home_one_register M qa qb ha1 ha0 hb1 l (F + (v + 2)) v
      (by rw [hNSlen] at hlen; omega) (by omega) hsep hrun
    have hstart : F + (regfileNS (v :: tl)).length = F + (v + 2) + (regfileNS tl).length := by
      rw [hNSlen]; omega
    rw [hstart]
    exact (h1.cast M (by congr 2)).trans M (h2.cast M (by congr 2; omega))

include ha1 ha0 hb1 hb0 hz0 hz1 in
/-- **Getting home, for any operation and either return.** From the file's first separator —
with `blk` the registers to its left — the machine crosses them, steps into the gap, crosses it,
and erases the end-of-pointer mark, restoring the pointer and the gap to what they were when the
operation began.

`SEL`, `INC` and both branches of `DECNZ` finish this way; only the states differ, and `2.ret2`
differs from `2.ret1` solely in ending at `break.1` rather than `break.0`. -/
theorem walk_home_gen (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sl : ℕ) (blk : List ℕ)
    (tail : List (Fin 2)) (hfile : regfile regs sl = regfileNS blk ++ 0 :: tail) (hz : 2 ≤ z) :
    ReachesM M
      ⟨qa, tapeAt (tape (ip ++ [1]) (z - 1) regs sl)
        (1 + ip.length + z + (regfileNS blk).length)⟩
      ⟨qbrk, tapeAt (tape ip z regs sl) ip.length⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hRlen : (regfile regs sl).length = (regfileNS blk).length + 1 + tail.length := by
    rw [hfile]; simp; omega
  have hLlen : (tape (ip ++ [1]) (z - 1) regs sl).length
      = ip.length + 1 + (z - 1) + (regfile regs sl).length + 1 := by rw [tape_length, hIP]
  have hdrop : (tape (ip ++ [1]) (z - 1) regs sl).drop (1 + ip.length + z)
      = regfileNS blk ++ 0 :: tail := by
    rw [show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) by rw [hIP]; omega,
      tape_drop_file, hfile]
  have h1 := home_block M qa qb ha1 ha0 hb1 tail blk _ (1 + ip.length + z) hdrop
    (by rw [hLlen, hRlen]; omega)
  have hc0 : (tape (ip ++ [1]) (z - 1) regs sl).getD (1 + ip.length + z) default = 0 := by
    rw [show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) + 0 by rw [hIP]; omega,
      tape_file_cell, hfile]
    exact regfile_head_zero_ns blk tail
  have hc1 : (tape (ip ++ [1]) (z - 1) regs sl).getD (1 + ip.length + z - 1) default = 0 :=
    tape_gap_zero (ip ++ [1]) (z - 1) _ _ _ (by rw [hIP]; omega) (by rw [hIP]; omega)
  have h2 := home_to_gap M qa qb qz ha0 hb0 _ (1 + ip.length + z)
    (by rw [hLlen, hRlen]; omega) (by omega) hc0 hc1
  have hmark : (tape (ip ++ [1]) (z - 1) regs sl).getD (ip.length + 1) default = 1 :=
    tape_last_cell ip 1 (z - 1) _ _
  have h3 := home_cross_gap M qz qbrk hz0 hz1 _ (1 + ip.length + z - 2) (z - 2)
    (by rw [hLlen, hRlen]; omega) (by omega)
    (fun j hj hj' => tape_gap_zero (ip ++ [1]) (z - 1) _ _ j (by rw [hIP]; omega)
      (by rw [hIP]; omega))
    (by rw [show 1 + ip.length + z - 2 - (z - 2) = ip.length + 1 by omega]; exact hmark)
  rw [show 1 + ip.length + z - 2 - (z - 2) = ip.length + 1 by omega] at h3
  have hset : (tape (ip ++ [1]) (z - 1) regs sl).set (ip.length + 1) 0 = tape ip z regs sl := by
    rw [tape_set_last ip 1 0 (z - 1) _ _, tape_trailing_zero]
    congr 1
    omega
  rw [hset, show ip.length + 1 - 1 = ip.length from rfl] at h3
  exact ((h1.trans M (h2.cast M (by congr 2))).trans M (h3.cast M (by congr 2)))

include ha1 ha0 hb1 hb0 hz0 hz1 in
/-- **The walk home from the end of the file, on the padded tape.** `DECNZ` finishes past the
last register, so its walk starts in the padding and crosses *every* register on the way back.
Everything else is as before; the padding is invisible once the head moves left. -/
theorem walk_home_all (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (t : ℕ) (ht : 1 ≤ t)
    (hne : regs ≠ []) (hz : 2 ≤ z) :
    ReachesM M
      ⟨qa, tapeAt (tapeP (ip ++ [1]) (z - 1) regs regs.length t)
        (1 + ip.length + z + (regfileNS regs).length)⟩
      ⟨qbrk, tapeAt (tapeP ip z regs regs.length t) ip.length⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hLlen : (tapeP (ip ++ [1]) (z - 1) regs regs.length t).length
      = ip.length + 1 + (z - 1) + (regfileNS regs).length + 1 + t := by
    rw [tapeP_length, hIP, regfile_unsel]
  have hpad : List.replicate t (0 : Fin 2) = 0 :: List.replicate (t - 1) 0 := by
    rw [← List.replicate_succ]
    congr 1
    omega
  have hdrop : (tapeP (ip ++ [1]) (z - 1) regs regs.length t).drop (1 + ip.length + z)
      = regfileNS regs ++ 0 :: List.replicate (t - 1) 0 := by
    rw [tapeP, show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) by rw [hIP]; omega,
      List.drop_append_of_le_length (by rw [tape_length]; omega), tape_drop_file, regfile_unsel,
      hpad]
  have h1 := home_block M qa qb ha1 ha0 hb1 (List.replicate (t - 1) 0) regs _
    (1 + ip.length + z) hdrop (by rw [hLlen]; omega)
  have hc0 : (tapeP (ip ++ [1]) (z - 1) regs regs.length t).getD (1 + ip.length + z) default
      = 0 := by
    rw [show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) + 0 by rw [hIP]; omega,
      tapeP_file_cell _ _ _ _ _ _ (by rw [regfile_unsel]; cases regs with
        | nil => exact absurd rfl hne
        | cons v r => simp [regfileNS, regCells])]
    exact regfile_head_zero regs regs.length hne
  have hc1 : (tapeP (ip ++ [1]) (z - 1) regs regs.length t).getD (1 + ip.length + z - 1) default
      = 0 := by
    rw [tapeP, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [tape_length, hIP]; omega),
      ← List.getD_eq_getElem?_getD]
    exact tape_gap_zero (ip ++ [1]) (z - 1) _ _ _ (by rw [hIP]; omega) (by rw [hIP]; omega)
  have h2 := home_to_gap M qa qb qz ha0 hb0 _ (1 + ip.length + z) (by rw [hLlen]; omega)
    (by omega) hc0 hc1
  have hmark : (tapeP (ip ++ [1]) (z - 1) regs regs.length t).getD (ip.length + 1) default = 1 := by
    rw [tapeP, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [tape_length, hIP]; omega),
      ← List.getD_eq_getElem?_getD]
    exact tape_last_cell ip 1 (z - 1) _ _
  have h3 := home_cross_gap M qz qbrk hz0 hz1 _ (1 + ip.length + z - 2) (z - 2)
    (by rw [hLlen]; omega) (by omega)
    (fun j hj hj' => by
      rw [tapeP, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [tape_length, hIP]; omega),
        ← List.getD_eq_getElem?_getD]
      exact tape_gap_zero (ip ++ [1]) (z - 1) _ _ j (by rw [hIP]; omega) (by rw [hIP]; omega))
    (by rw [show 1 + ip.length + z - 2 - (z - 2) = ip.length + 1 by omega]; exact hmark)
  rw [show 1 + ip.length + z - 2 - (z - 2) = ip.length + 1 by omega] at h3
  have hset : (tapeP (ip ++ [1]) (z - 1) regs regs.length t).set (ip.length + 1) 0
      = tapeP ip z regs regs.length t := by
    rw [tapeP, set_append_lt _ _ _ _ (by rw [tape_length, hIP]; omega),
      tape_set_last ip 1 0 (z - 1) _ _, tape_trailing_zero,
      show z - 1 + 1 = z by omega, tapeP]
  rw [hset, show ip.length + 1 - 1 = ip.length from rfl] at h3
  exact ((h1.trans M (h2.cast M (by congr 2))).trans M (h3.cast M (by congr 2)))

end HomeWalk

/-! ### Instruction-pointer surgery

Both walks run right-to-left, so they are defined on the reversed pointer.
-/

/-- `break.k` on the reversed pointer: erase cdr-descents; each car-bit passed drops a level,
and at level 0 that bit is flipped to a cdr-bit instead of erased. -/
def breakRev : ℕ → List (Fin 2) → List (Fin 2)
  | _, [] => []
  | k, x :: t => if x = 1 then breakRev k t
                 else match k with
                      | 0 => 1 :: t
                      | k + 1 => breakRev k t

/-- `continue.j` on the reversed pointer: erase back past `j` cdr-bits. `j = 0` is the walk
home and changes nothing. -/
def contRev : ℕ → List (Fin 2) → List (Fin 2)
  | 0, l => l
  | _, [] => []
  | j + 1, x :: t => if x = 1 then contRev j t else contRev (j + 1) t

/-- Finish the current branch and move on: `break.k` applied to the pointer. -/
def breakIP (k : ℕ) (ip : List (Fin 2)) : List (Fin 2) := (breakRev k ip.reverse).reverse

/-- Pop `j` levels: `continue.j` applied to the pointer. -/
def contIP (j : ℕ) (ip : List (Fin 2)) : List (Fin 2) := (contRev j ip.reverse).reverse

/-- A descent into the car extends the pointer by a `0`; this is what the dispatcher does when
it walks off the end of the pointer onto blank tape. -/
def descend (ip : List (Fin 2)) : List (Fin 2) := ip ++ [0]

@[simp] theorem contIP_zero (ip : List (Fin 2)) : contIP 0 ip = ip := by
  simp [contIP, contRev]

/-- `break.0` after a car-descent is the sibling step: it undoes the descent and takes the cdr. -/
theorem breakIP_descend (ip : List (Fin 2)) : breakIP 0 (descend ip) = ip ++ [1] := by
  simp [breakIP, descend, breakRev]

/-- `break.0` erases a run of cdr-descents before flipping. -/
theorem breakIP_ones (ip : List (Fin 2)) (m : ℕ) :
    breakIP 0 (descend ip ++ List.replicate m 1) = ip ++ [1] := by
  induction m with
  | zero => simpa using breakIP_descend ip
  | succ m ih =>
    have : descend ip ++ List.replicate (m + 1) 1 = (descend ip ++ List.replicate m 1) ++ [1] := by
      simp [List.replicate_succ', List.append_assoc]
    rw [this]
    simpa [breakIP, breakRev] using ih

/-! ### `break.0`

The break walk erases the trailing cdr-descents and flips the car-bit below them, which is
`breakIP 0`. Stated on the tape it is tidy, because an erased pointer cell simply *becomes* gap:
`tape (X ++ [0]) z = tape X (z + 1)`. So the pointer shortens and the gap grows by exactly as
much, and no cell of the register file is touched.

The flip — the step that makes `break.0` sequential composition — is below. The erase-run
induction that precedes it is not yet written; it is the same shape as `break_flip` iterated,
using `tape_trailing_zero` at each step.
-/

section Break

variable {n : ℕ} (M : Machine n 2) (qb qc : Fin n)
  (hb1 : M qb 1 = some (qb, ⟨Dir.left, 0⟩))
  (hb0 : M qb 0 = some (qc, ⟨Dir.left, 1⟩))

include hb1 in
/-- Erase the trailing run of cdr-descents; each erased cell becomes gap. -/
theorem break_ones : ∀ (m : ℕ) (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ),
    ReachesM M
      ⟨qb, tapeAt (tape (X ++ List.replicate m 1) z regs sel) (X.length + m)⟩
      ⟨qb, tapeAt (tape X (z + m) regs sel) X.length⟩ := by
  intro m
  induction m with
  | zero => intro X z regs sel; simpa using ReachesM.refl M _
  | succ m ih =>
    intro X z regs sel
    have hY : (X ++ List.replicate m 1).length = X.length + m := by simp
    have hsplit : X ++ List.replicate (m + 1) 1 = (X ++ List.replicate m 1) ++ [1] := by
      rw [List.append_assoc]
      congr 1
      simp [List.replicate_succ']
    have hlt : (X ++ List.replicate m 1).length + 1
        < (tape ((X ++ List.replicate m 1) ++ [1]) z regs sel).length := by
      rw [tape_length]; simp; omega
    have h1 := step_write_left M qb qb (tape ((X ++ List.replicate m 1) ++ [1]) z regs sel)
      ((X ++ List.replicate m 1).length + 1) hlt (by omega) 0
      (by rw [tape_last_cell]; exact hb1)
    rw [tape_set_last, tape_trailing_zero] at h1
    simp only [Nat.add_sub_cancel] at h1
    rw [hY] at h1
    have h2 := ih X (z + 1) regs sel
    rw [show z + 1 + m = z + (m + 1) by omega] at h2
    rw [hsplit]
    exact h1.trans M h2

include hb0 in
/-- Flip the car-bit below them: `break.0` is finished, and this is the sibling step. -/
theorem break_flip (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM M ⟨qb, tapeAt (tape (X ++ [0]) z regs sel) (X.length + 1)⟩
      ⟨qc, tapeAt (tape (X ++ [1]) z regs sel) X.length⟩ := by
  have hcell : (tape (X ++ [0]) z regs sel).getD (X.length + 1) default = 0 := by
    simp only [tape, List.append_assoc, List.cons_append, List.singleton_append]
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
    simp
  have hlt : X.length + 1 < (tape (X ++ [0]) z regs sel).length := by
    rw [tape_length]; simp; omega
  have h := step_write_left M qb qc (tape (X ++ [0]) z regs sel) (X.length + 1) hlt (by omega) 1
    (by rw [hcell]; exact hb0)
  rw [tape_set_last X 0 1 z regs sel] at h
  simpa using h

include hb1 hb0 in
/-- **`break.0` in full.** Erase the trailing cdr-descents, then flip the car-bit below them —
which is exactly `breakIP 0`, and leaves the register file untouched. -/
theorem break_run (X : List (Fin 2)) (m z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM M
      ⟨qb, tapeAt (tape (descend X ++ List.replicate m 1) z regs sel) (X.length + 1 + m)⟩
      ⟨qc, tapeAt (tape (breakIP 0 (descend X ++ List.replicate m 1)) (z + m) regs sel) X.length⟩ := by
  have hlen : (descend X).length = X.length + 1 := by simp [descend]
  have h1 := break_ones M qb hb1 m (descend X) z regs sel
  rw [hlen] at h1
  have h2 := break_flip M qb qc hb0 X (z + m) regs sel
  rw [breakIP_ones X m]
  exact h1.trans M (h2.cast M rfl)

section Break1

variable {n : ℕ} (M : Machine n 2) (qb1 qb0 qc : Fin n)
  (h11 : M qb1 1 = some (qb1, ⟨Dir.left, 0⟩))
  (h10 : M qb1 0 = some (qb0, ⟨Dir.left, 0⟩))
  (h01 : M qb0 1 = some (qb0, ⟨Dir.left, 0⟩))
  (h00 : M qb0 0 = some (qc, ⟨Dir.left, 1⟩))

include h11 h10 h01 h00 in
/-- **`break.1`.** Erase the trailing cdr-descents, erase the car-bit below them outright — that
is the extra level — then finish as `break.0` does: erase the next run and flip the bit below it.

This is what a failing `decnz` performs, and it is why the operation is a conditional: the
program point it resumes at is one level further out than a successful one. -/
theorem break1_run (X : List (Fin 2)) (m1 m2 z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM M
      ⟨qb1, tapeAt (tape (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1)
        z regs sel) (X.length + 1 + m1 + 1 + m2)⟩
      ⟨qc, tapeAt (tape (X ++ [1]) (z + m2 + 1 + m1) regs sel) X.length⟩ := by
  have hY : (descend (descend X ++ List.replicate m1 1)).length = X.length + 1 + m1 + 1 := by
    simp [descend]
    omega
  -- erase the trailing run at level 1
  have h1 := break_ones M qb1 h11 m2 (descend (descend X ++ List.replicate m1 1)) z regs sel
  rw [hY] at h1
  -- drop a level: the car-bit is erased outright, and becomes gap
  have hcell : (tape (descend (descend X ++ List.replicate m1 1)) (z + m2) regs sel).getD
      ((descend X ++ List.replicate m1 1).length + 1) default = 0 := by
    rw [descend]
    exact tape_last_cell _ 0 (z + m2) regs sel
  have hlt : (descend X ++ List.replicate m1 1).length + 1
      < (tape (descend (descend X ++ List.replicate m1 1)) (z + m2) regs sel).length := by
    simp [tape_length, descend]
    omega
  have h2 := step_same_left M qb1 qb0 _ ((descend X ++ List.replicate m1 1).length + 1) hlt
    (by omega) (by rw [hcell]; exact h10)
  simp only [Nat.add_sub_cancel] at h2
  rw [show descend (descend X ++ List.replicate m1 1)
      = (descend X ++ List.replicate m1 1) ++ [0] from rfl, tape_trailing_zero] at h1 h2
  -- and finish as `break.0`
  have h3 := break_run M qb0 qc h01 h00 X m1 (z + m2 + 1) regs sel
  rw [breakIP_ones] at h3
  have hlen2 : (descend X ++ List.replicate m1 1).length = X.length + 1 + m1 := by
    simp [descend]
    omega
  rw [hlen2] at h2
  exact ((h1.cast M (by congr 2)).trans M h2).trans M h3

end Break1

section BreakK

variable {n : ℕ} (M : Machine n 2)

/-- `X` extended by the levels `ms = [m₀, …, mⱼ]`: a car-descent then `mᵢ` cdr-descents, for
each level. This is the shape of a pointer `j+1` levels below `X`. -/
def levels (X : List (Fin 2)) : List ℕ → List (Fin 2)
  | [] => X
  | m :: ms => levels (descend X ++ List.replicate m 1) ms

@[simp] theorem levels_length (X : List (Fin 2)) : ∀ ms : List ℕ,
    (levels X ms).length = X.length + ms.length + ms.sum := by
  intro ms
  induction ms generalizing X with
  | nil => simp [levels]
  | cons m ms ih => simp [levels, ih, descend]; omega

theorem levels_append (X : List (Fin 2)) : ∀ (ms ns : List ℕ),
    levels X (ms ++ ns) = levels (levels X ms) ns := by
  intro ms
  induction ms generalizing X with
  | nil => intro ns; rfl
  | cons m ms ih => intro ns; simp [levels, ih]

/-- `levels` only appends to `X`. -/
theorem levels_eq_append (X : List (Fin 2)) : ∀ ms : List ℕ, levels X ms = X ++ levels [] ms := by
  intro ms
  induction ms generalizing X with
  | nil => simp [levels]
  | cons m ms ih =>
    rw [levels, ih, levels, ih (descend [] ++ List.replicate m 1)]
    simp [descend]

/-- The states `break.0 … break.j`, with the rows that make them a break tower. -/
structure BreakTower (j : ℕ) where
  st : ℕ → Fin n
  qc : Fin n
  erase : ∀ i, i ≤ j → M (st i) 1 = some (st i, ⟨Dir.left, 0⟩)
  drop : ∀ i, i < j → M (st (i + 1)) 0 = some (st i, ⟨Dir.left, 0⟩)
  flip : M (st 0) 0 = some (qc, ⟨Dir.left, 1⟩)

/-- **`break.j`, for every `j`.** Erase `j+1` levels of the pointer, flipping the last car-bit:
`levels X ms ↦ X ++ [1]` when `ms` has `j+1` entries. `j = 0` is `break_run`, `j = 1` is
`break1_run`, and `j = 4` is the multi-level exit the Markov program uses four times. -/
theorem breakk_run (j : ℕ) (T : BreakTower M j) :
    ∀ (ms : List ℕ), ms.length = j + 1 → ∀ (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ),
      ReachesM M
        ⟨T.st j, tapeAt (tape (levels X ms) z regs sel) (levels X ms).length⟩
        ⟨T.qc, tapeAt (tape (X ++ [1]) (z + ms.length + ms.sum - 1) regs sel) X.length⟩ := by
  induction j with
  | zero =>
    intro ms hms X z regs sel
    obtain ⟨m, rfl⟩ : ∃ m, ms = [m] := by
      cases ms with
      | nil => simp at hms
      | cons m t => cases t with
        | nil => exact ⟨m, rfl⟩
        | cons _ _ => simp at hms
    have h := break_run M (T.st 0) T.qc (T.erase 0 (le_refl _)) T.flip X m z regs sel
    rw [breakIP_ones] at h
    simp only [levels, List.length_singleton, List.sum_cons, List.sum_nil]
    have hl : (descend X ++ List.replicate m 1).length = X.length + 1 + m := by
      simp [descend]; omega
    rw [hl, show z + 1 + (m + 0) - 1 = z + m by omega]
    exact h
  | succ j ih =>
    intro ms hms X z regs sel
    -- peel the *deepest* level: it is the one erased first
    obtain ⟨ms', m, rfl⟩ : ∃ ms' m, ms = ms' ++ [m] := by
      rcases List.eq_nil_or_concat ms with h | ⟨ms', m, h⟩
      · rw [h] at hms; simp at hms
      · exact ⟨ms', m, by rw [h, List.concat_eq_append]⟩
    have hms' : ms'.length = j + 1 := by simp at hms; omega
    let T' : BreakTower M j :=
      { st := T.st, qc := T.qc,
        erase := fun i hi => T.erase i (by omega),
        drop := fun i hi => T.drop i (by omega),
        flip := T.flip }
    rw [levels_append, levels]
    simp only [levels]
    -- top level: erase its cdr-run in `st (j+1)`, drop through its car-bit into `st j`
    set Y := levels X ms' with hY
    have hYlen : Y.length = X.length + ms'.length + ms'.sum := by rw [hY, levels_length]
    have h1 := break_ones M (T.st (j + 1)) (T.erase (j + 1) (le_refl _)) m (descend Y) z regs sel
    have hdl : (descend Y).length = Y.length + 1 := by simp [descend]
    rw [hdl] at h1
    have hcell : (tape (descend Y) (z + m) regs sel).getD (Y.length + 1) default = 0 := by
      rw [descend]; exact tape_last_cell Y 0 (z + m) regs sel
    have hlt : Y.length + 1 < (tape (descend Y) (z + m) regs sel).length := by
      simp [tape_length, descend]; omega
    have h2 := step_same_left M (T.st (j + 1)) (T.st j) _ (Y.length + 1) hlt (by omega)
      (by rw [hcell]; exact T.drop j (by omega))
    rw [show descend Y = Y ++ [0] from rfl, tape_trailing_zero] at h1 h2
    simp only [Nat.add_sub_cancel] at h2
    -- the remaining `j+1` levels, by the induction hypothesis
    have h3 := ih T' ms' hms' X (z + m + 1) regs sel
    rw [← hY] at h3
    have hlen2 : (descend Y ++ List.replicate m 1).length = Y.length + 1 + m := by
      simp [descend]; omega
    rw [hlen2]
    have h3' : ReachesM M ⟨T.st j, tapeAt (tape Y (z + m + 1) regs sel) Y.length⟩
        ⟨T.qc, tapeAt (tape (X ++ [1]) (z + (ms' ++ [m]).length + (ms' ++ [m]).sum - 1) regs sel)
          X.length⟩ := by
      refine h3.cast M ?_
      congr 3
      simp
      omega
    exact (h1.trans M h2).trans M h3'

end BreakK

section Continue1

variable {n : ℕ} (M : Machine n 2) (qc1 qc0 : Fin n)
  (h11 : M qc1 1 = some (qc0, ⟨Dir.left, 0⟩))
  (h10 : M qc1 0 = some (qc1, ⟨Dir.left, 0⟩))

include h11 h10 in
/-- **`continue.1`, the loop back-edge.** Measured on the machine: the exit node's cdr branch
erases the pointer's last `1` and steps left into `continue.1`; `continue.1` erases one more `1`
and steps into `continue.0`, which reads the `0` below and dispatches. The pointer
`X ++ [0] ++ [1, 1]` therefore becomes `X ++ [0]`: the car-descent is *kept*, so the next walk
descends from the loop head again, which is how the body repeats.

The two erased `1`s are the loop's `while_decnz(…)` cdr-descents — the "true" branch of the test
and the "end of body" cell. The lemma is stated for that shape, which is the only one the
compiler emits (a loop body is `pairs`-nested exactly one level under its test). -/
theorem continue1_run (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM M
      ⟨qc1, tapeAt (tape (X ++ [1]) (z + 1) regs sel) (X.length + 1)⟩
      ⟨qc0, tapeAt (tape X (z + 2) regs sel) X.length⟩ := by
  have hcell : (tape (X ++ [1]) (z + 1) regs sel).getD (X.length + 1) default = 1 :=
    tape_last_cell X 1 (z + 1) regs sel
  have hlt : X.length + 1 < (tape (X ++ [1]) (z + 1) regs sel).length := by
    simp [tape_length]; omega
  have h := step_write_left M qc1 qc0 _ (X.length + 1) hlt (by omega) 0 (by rw [hcell]; exact h11)
  have hset : (tape (X ++ [1]) (z + 1) regs sel).set (X.length + 1) 0 = tape X (z + 2) regs sel := by
    rw [tape_set_last X 1 0 (z + 1) regs sel,
      show X ++ [(0 : Fin 2)] = X ++ [0] from rfl, tape_trailing_zero]
  rw [hset] at h
  simpa using h

end Continue1

section Continue2

variable {n : ℕ} (M : Machine n 2) (qc2 qc1 qc0 : Fin n)
  (h21 : M qc2 1 = some (qc1, ⟨Dir.left, 0⟩))
  (h10 : M qc1 0 = some (qc1, ⟨Dir.left, 0⟩))
  (h11 : M qc1 1 = some (qc0, ⟨Dir.left, 0⟩))

include h21 h10 h11 in
/-- **`continue.2`**, the back-edge of a label whose `continue_` sits two pairs deep, as in
`[v.decnz, [[v.decnz, [h.inc, continue_H]], odd]]`: the pointer below the label is `[1, 0, 1, 1]`
(cdr, car, cdr, cdr). After the exit node has erased the last `1`, `continue.2` erases the next
`1`, `continue.1` skips the `0` and erases the `1` below it, and `continue.0` is entered at the
label's own pointer: `X ++ [1, 0, 1] ↦ X`, four cells returned to the gap. -/
theorem continue2_run (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM M
      ⟨qc2, tapeAt (tape (X ++ [1, 0, 1]) (z + 1) regs sel) (X.length + 3)⟩
      ⟨qc0, tapeAt (tape X (z + 4) regs sel) X.length⟩ := by
  have e1 : X ++ [1, 0, 1] = (X ++ [1, 0]) ++ [1] := by simp
  have e2 : X ++ [1, 0] = (X ++ [1]) ++ [0] := by simp
  -- step 1: continue.2 erases the last 1
  have hc1 : (tape (X ++ [1, 0, 1]) (z + 1) regs sel).getD (X.length + 3) default = 1 := by
    rw [e1]; have := tape_last_cell (X ++ [1, 0]) 1 (z + 1) regs sel; simpa using this
  have hl1 : X.length + 3 < (tape (X ++ [1, 0, 1]) (z + 1) regs sel).length := by
    simp [tape_length]; omega
  have s1 := step_write_left M qc2 qc1 _ (X.length + 3) hl1 (by omega) 0 (by rw [hc1]; exact h21)
  have hset1 : (tape (X ++ [1, 0, 1]) (z + 1) regs sel).set (X.length + 3) 0
      = tape ((X ++ [1]) ++ [0]) (z + 2) regs sel := by
    rw [e1, show X.length + 3 = (X ++ [1, 0]).length + 1 by simp, tape_set_last,
      show (X ++ [1, 0]) ++ [(0 : Fin 2)] = ((X ++ [1]) ++ [0]) ++ [0] by simp, tape_trailing_zero]
  rw [hset1, show X.length + 3 - 1 = (X ++ [1]).length + 1 by simp] at s1
  -- step 2: continue.1 skips the 0
  have hc2 : (tape ((X ++ [1]) ++ [0]) (z + 2) regs sel).getD ((X ++ [1]).length + 1) default = 0 :=
    tape_last_cell (X ++ [1]) 0 (z + 2) regs sel
  have hl2 : (X ++ [1]).length + 1 < (tape ((X ++ [1]) ++ [0]) (z + 2) regs sel).length := by
    simp [tape_length]; omega
  have s2 := step_write_left M qc1 qc1 _ ((X ++ [1]).length + 1) hl2 (by simp) 0 (by rw [hc2]; exact h10)
  have hset2 : (tape ((X ++ [1]) ++ [0]) (z + 2) regs sel).set ((X ++ [1]).length + 1) 0
      = tape (X ++ [1]) (z + 3) regs sel := by
    rw [tape_set_last (X ++ [1]) 0 0 (z + 2) regs sel, tape_trailing_zero]
  rw [hset2] at s2
  have e3 : (X ++ [1]).length + 1 - 1 = X.length + 1 := by simp
  rw [e3] at s2
  -- step 3: continue.1 erases the 1 below
  have hc3 : (tape (X ++ [1]) (z + 3) regs sel).getD (X.length + 1) default = 1 :=
    tape_last_cell X 1 (z + 3) regs sel
  have hl3 : X.length + 1 < (tape (X ++ [1]) (z + 3) regs sel).length := by
    simp [tape_length]; omega
  have s3 := step_write_left M qc1 qc0 _ (X.length + 1) hl3 (by omega) 0 (by rw [hc3]; exact h11)
  have hset3 : (tape (X ++ [1]) (z + 3) regs sel).set (X.length + 1) 0 = tape X (z + 4) regs sel := by
    rw [tape_set_last X 1 0 (z + 3) regs sel, show X ++ [(0 : Fin 2)] = X ++ [0] from rfl, tape_trailing_zero]
  rw [hset3, show X.length + 1 - 1 = X.length by omega] at s3
  exact (s1.trans M s2).trans M s3

end Continue2

end Break

/-! ### Dispatch

Once an operation has finished, `6.continue.0` walks left along the instruction pointer without
changing it, and `4.dispatch.k` counts the blanks it passes. Inside the pointer a run of blanks
is always shorter than `k`, so any such run sends the walk back to `6.continue.0`; only the
genuinely blank tape to the left of the marker is long enough to let the count reach the end,
and that is what tells the machine it has found the pointer's start. `5.root` then walks back
right to the marker and enters the decision DAG.

Stated over a machine whose dispatch depth is 4, which is the Markov machine's.
-/

section Dispatch

variable {n : ℕ} (M : Machine n 2) (qc0 q1 q2 q3 q4 qr qdag : Fin n)
  (hc1 : M qc0 1 = some (qc0, ⟨Dir.left, 1⟩))
  (hc0 : M qc0 0 = some (q1, ⟨Dir.left, 0⟩))
  (h10 : M q1 0 = some (q2, ⟨Dir.left, 0⟩))
  (h20 : M q2 0 = some (q3, ⟨Dir.left, 0⟩))
  (h30 : M q3 0 = some (q4, ⟨Dir.left, 0⟩))
  (h40 : M q4 0 = some (qr, ⟨Dir.right, 0⟩))
  (hr0 : M qr 0 = some (qr, ⟨Dir.right, 0⟩))
  (hr1 : M qr 1 = some (qdag, ⟨Dir.right, 1⟩))
  (h11 : M q1 1 = some (qc0, ⟨Dir.left, 1⟩))
  (h21 : M q2 1 = some (qc0, ⟨Dir.left, 1⟩))
  (h31 : M q3 1 = some (qc0, ⟨Dir.left, 1⟩))
  (h41 : M q4 1 = some (qc0, ⟨Dir.left, 1⟩))

/-- The dispatcher's five states, indexed by the counter. -/
def dstate (qc0 q1 q2 q3 q4 : Fin n) : ℕ → Fin n
  | 0 => qc0
  | 1 => q1
  | 2 => q2
  | 3 => q3
  | _ => q4

include hc1 hc0 h10 h20 h30 h40 hr0 hr1 h11 h21 h31 h41 in
/-- **The dispatcher, from the marker leftwards.** With the head on the left-hand marker in
`6.continue.0`, the machine steps into the blank tape, counts four blanks, turns round, walks
back to the marker and enters the decision DAG at the pointer's first cell. -/
theorem dispatch_turn (l : List (Fin 2)) (b k : ℕ) (hb : 5 ≤ b) (hk : k < 5)
    (hmark : l.getD 0 default = 1) (hl : 0 < l.length) :
    ReachesM M ⟨dstate qc0 q1 q2 q3 q4 k, tapeAt (List.replicate b 0 ++ l) b⟩
      ⟨qdag, tapeAt (List.replicate b 0 ++ l) (b + 1)⟩ := by
  have hpad : ∀ j, j < b → (List.replicate b (0 : Fin 2) ++ l).getD j default = 0 :=
    fun j hj => getD_replicate_append b 0 l j hj
  have hm : (List.replicate b (0 : Fin 2) ++ l).getD b default = 1 := by
    have h := getD_append_add (List.replicate b (0 : Fin 2)) l 0
    simp only [List.length_replicate, Nat.add_zero] at h
    rw [h]
    exact hmark
  have hlen : b < (List.replicate b (0 : Fin 2) ++ l).length := by simp; omega
  -- left over the marker, then four blanks
  have s0 : ReachesM M ⟨dstate qc0 q1 q2 q3 q4 k, tapeAt (List.replicate b (0 : Fin 2) ++ l) b⟩
      ⟨qc0, tapeAt (List.replicate b (0 : Fin 2) ++ l) (b - 1)⟩ := by
    match k, hk with
    | 0, _ => exact step_same_left M _ _ _ b hlen (by omega) (by rw [hm]; exact hc1)
    | 1, _ => exact step_same_left M _ _ _ b hlen (by omega) (by rw [hm]; exact h11)
    | 2, _ => exact step_same_left M _ _ _ b hlen (by omega) (by rw [hm]; exact h21)
    | 3, _ => exact step_same_left M _ _ _ b hlen (by omega) (by rw [hm]; exact h31)
    | 4, _ => exact step_same_left M _ _ _ b hlen (by omega) (by rw [hm]; exact h41)
  have s1 := step_same_left M qc0 q1 (List.replicate b (0 : Fin 2) ++ l) (b - 1) (by omega) (by omega)
    (by rw [hpad (b - 1) (by omega)]; exact hc0)
  have s2 := step_same_left M q1 q2 (List.replicate b (0 : Fin 2) ++ l) (b - 2) (by omega) (by omega)
    (by rw [hpad (b - 2) (by omega)]; exact h10)
  have s3 := step_same_left M q2 q3 (List.replicate b (0 : Fin 2) ++ l) (b - 3) (by omega) (by omega)
    (by rw [hpad (b - 3) (by omega)]; exact h20)
  have s4 := step_same_left M q3 q4 (List.replicate b (0 : Fin 2) ++ l) (b - 4) (by omega) (by omega)
    (by rw [hpad (b - 4) (by omega)]; exact h30)
  -- turn round
  have s5 := step_same_right M q4 qr (List.replicate b (0 : Fin 2) ++ l) (b - 5) (by omega)
    (by rw [hpad (b - 5) (by omega)]; exact h40)
  -- back to the marker and into the DAG
  have s6 := scan_right M qr (List.replicate b (0 : Fin 2) ++ l) 4 (b - 4) (by simp; omega)
    (fun j hj hj' => by rw [hpad j (by omega)]; exact hr0)
  have s7 := step_same_right M qr qdag (List.replicate b (0 : Fin 2) ++ l) b hlen (by rw [hm]; exact hr1)
  have e1 : b - 1 - 1 = b - 2 := by omega
  have e2 : b - 2 - 1 = b - 3 := by omega
  have e3 : b - 3 - 1 = b - 4 := by omega
  have e4 : b - 4 - 1 = b - 5 := by omega
  have e5 : b - 5 + 1 = b - 4 := by omega
  have e6 : b - 4 + 4 = b := by omega
  rw [e1] at s1
  rw [e2] at s2
  rw [e3] at s3
  rw [e4] at s4
  rw [e5] at s5
  rw [e6] at s6
  exact ((((((s0.trans M s1).trans M s2).trans M s3).trans M s4).trans M s5).trans M s6).trans M s7

/-- The counter the dispatcher carries: how many blanks it has seen in a row. Reading a `1`
resets it; reading a `0` advances it, and reaching 5 is what makes the walk turn round. -/
def dcount (l : List (Fin 2)) : ℕ → ℕ → ℕ → ℕ
  | k, _, 0 => k
  | k, i, s + 1 => dcount l (if l.getD i default = 1 then 0 else k + 1) (i - 1) s

/-- The pointer is *run-length limited in blanks*: walking left from `i`, the dispatcher's
counter never reaches 5, so it never turns round early. This is a property of the compiler — the
decision DAG is built so no path has five consecutive car-descents — not of the framework, so it
enters the refinement as a hypothesis on the representation. -/
def GapBounded (l : List (Fin 2)) (i : ℕ) : Prop :=
  ∀ s, s ≤ i → dcount l 0 i s < 5

/-- In two symbols a cell is a `0` or a `1`. -/
theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

include hc1 hc0 h10 h20 h30 h11 h21 h31 h41 in
/-- **The dispatcher's walk along the instruction pointer.** Each cell either resets the counter
(a cdr-descent) or advances it (a car-descent); as long as the counter stays below 5 the walk
simply moves left, one cell per step, leaving the pointer untouched. -/
theorem dispatch_walk (l : List (Fin 2)) :
    ∀ (s i k : ℕ), i < l.length → k < 5 → s ≤ i →
      (∀ s', s' ≤ s → dcount l k i s' < 5) →
      ReachesM M ⟨dstate qc0 q1 q2 q3 q4 k, tapeAt l i⟩
        ⟨dstate qc0 q1 q2 q3 q4 (dcount l k i s), tapeAt l (i - s)⟩ := by
  intro s
  induction s with
  | zero => intro i k _ _ _ _; simpa [dcount] using ReachesM.refl M _
  | succ s ih =>
    intro i k hil hk hsi hsafe
    by_cases hcell : l.getD i default = 1
    · have hstep : ReachesM M ⟨dstate qc0 q1 q2 q3 q4 k, tapeAt l i⟩
          ⟨dstate qc0 q1 q2 q3 q4 0, tapeAt l (i - 1)⟩ := by
        match k, hk with
        | 0, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hcell]; exact hc1)
        | 1, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hcell]; exact h11)
        | 2, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hcell]; exact h21)
        | 3, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hcell]; exact h31)
        | 4, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hcell]; exact h41)
      have h2 := ih (i - 1) 0 (by omega) (by omega) (by omega)
        (fun s' hs' => by
          have h := hsafe (s' + 1) (by omega)
          rw [dcount, if_pos hcell] at h
          exact h)
      refine (hstep.trans M h2).cast M ?_
      congr 2
      · rw [dcount, if_pos hcell]
      · omega
    · have hc : l.getD i default = 0 := by
        rcases fin2_cases (l.getD i default) with h | h
        · exact h
        · exact absurd h hcell
      have hk1 : k + 1 < 5 := by
        have h := hsafe 1 (by omega)
        rw [dcount, if_neg hcell, dcount] at h
        exact h
      have hstep : ReachesM M ⟨dstate qc0 q1 q2 q3 q4 k, tapeAt l i⟩
          ⟨dstate qc0 q1 q2 q3 q4 (k + 1), tapeAt l (i - 1)⟩ := by
        match k, hk1 with
        | 0, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hc]; exact hc0)
        | 1, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hc]; exact h10)
        | 2, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hc]; exact h20)
        | 3, _ => exact step_same_left M _ _ l i hil (by omega) (by rw [hc]; exact h30)
      have h2 := ih (i - 1) (k + 1) (by omega) hk1 (by omega)
        (fun s' hs' => by
          have h := hsafe (s' + 1) (by omega)
          rw [dcount, if_neg hcell] at h
          exact h)
      refine (hstep.trans M h2).cast M ?_
      congr 2
      · rw [dcount, if_neg hcell]
      · omega

include hc1 hc0 h10 h20 h30 h40 hr0 hr1 h11 h21 h31 h41 in
/-- **Dispatch, end to end.** From `6.continue.0` at the far end of the instruction pointer, the
machine walks left to the marker, off into the blank tape, turns round, and enters the decision
DAG on the pointer's first cell — leaving the tape exactly as it found it.

The only hypothesis about the *program* in the whole framework is `hsafe`: the pointer holds no
five consecutive car-descents, so the counter never fires early. -/
theorem dispatch_full (l : List (Fin 2)) (b i : ℕ) (hb : 5 ≤ b)
    (hlen : b + i < (List.replicate b (0 : Fin 2) ++ l).length)
    (hmark : l.getD 0 default = 1) (hl0 : 0 < l.length)
    (hsafe : ∀ s', s' ≤ i → dcount (List.replicate b (0 : Fin 2) ++ l) 0 (b + i) s' < 5) :
    ReachesM M ⟨qc0, tapeAt (List.replicate b 0 ++ l) (b + i)⟩
      ⟨qdag, tapeAt (List.replicate b 0 ++ l) (b + 1)⟩ := by
  have h1 := dispatch_walk M qc0 q1 q2 q3 q4 hc1 hc0 h10 h20 h30 h11 h21 h31 h41
    (List.replicate b 0 ++ l) i (b + i) 0 hlen (by omega) (by omega) hsafe
  have hk : dcount (List.replicate b (0 : Fin 2) ++ l) 0 (b + i) i < 5 := hsafe i (le_refl i)
  have h2 := dispatch_turn M qc0 q1 q2 q3 q4 qr qdag hc1 hc0 h10 h20 h30 h40 hr0 hr1
    h11 h21 h31 h41 l b (dcount (List.replicate b (0 : Fin 2) ++ l) 0 (b + i) i) hb hk hmark hl0
  refine (h1.cast M ?_).trans M h2
  congr 2
  omega

end Dispatch

/-! ### The decision DAG

A node of the compiled program emits

```
name 0 → write 0, R, car        name 1 → write 1, R, cdr
```

so walking right along the instruction pointer replays the path: each cell selects a branch and
the cell is written back unchanged. `dagWalk` is that walk as a function on paths, and
`dag_walk_run` says the machine performs it.

Past the end of the pointer the tape is blank, so a fresh descent reads 0, takes the car and
*extends* the pointer — which is why execution always walks to the leftmost leaf, and why the
instruction states are entered with a `0` already appended.
-/

section Dag

variable {n : ℕ} (M : Machine n 2)

/-- The branch a node takes on a given bit. -/
def dagNext (q : Fin n) (b : Fin 2) : Option (Fin n) := (M q b).map Prod.fst

/-- The node reached by following a path from `q`. -/
def dagWalk : Fin n → List (Fin 2) → Option (Fin n)
  | q, [] => some q
  | q, b :: p => (dagNext M q b).bind (fun q' => dagWalk q' p)

/-- A node is *transparent* on `b` when it writes the bit back and steps right — which is what
every decision-DAG node does, and what distinguishes it from an instruction or a break. -/
def Transparent (q : Fin n) (b : Fin 2) (q' : Fin n) : Prop :=
  M q b = some (q', ⟨Dir.right, b⟩)

/-- Every node along a path is transparent. -/
def DagPath : Fin n → List (Fin 2) → Prop
  | _, [] => True
  | q, b :: p => ∃ q', Transparent M q b q' ∧ DagPath q' p

theorem dagNext_of_transparent {q q' : Fin n} {b : Fin 2} (h : Transparent M q b q') :
    dagNext M q b = some q' := by
  rw [dagNext, h]
  rfl

/-- **The machine follows the decision DAG.** Given a path lying on the tape from `i`, every
node of which is transparent, the machine walks it and leaves the tape untouched. -/
theorem dag_walk_run : ∀ (p : List (Fin 2)) (q qend : Fin n) (l : List (Fin 2)) (i : ℕ),
    i + p.length ≤ l.length →
    (∀ j, j < p.length → l.getD (i + j) default = p.getD j default) →
    DagPath M q p →
    dagWalk M q p = some qend →
    ReachesM M ⟨q, tapeAt l i⟩ ⟨qend, tapeAt l (i + p.length)⟩ := by
  intro p
  induction p with
  | nil =>
    intro q qend l i _ _ _ hw
    rw [dagWalk] at hw
    simp only [Option.some.injEq] at hw
    subst hw
    simpa using ReachesM.refl M _
  | cons b p ih =>
    intro q qend l i hlen hcells hpath hw
    obtain ⟨q1, htr, hrest⟩ := hpath
    have hnext : dagNext M q b = some q1 := dagNext_of_transparent M htr
    rw [dagWalk, hnext] at hw
    simp only [Option.some_bind] at hw
    have hcell : l.getD i default = b := by
      have h := hcells 0 (by simp)
      simpa using h
    have hs : ReachesM M ⟨q, tapeAt l i⟩ ⟨q1, tapeAt l (i + 1)⟩ :=
      step_same_right M q q1 l i (by simp at hlen; omega) (by rw [hcell]; exact htr)
    have h2 := ih q1 qend l (i + 1) (by simp at hlen ⊢; omega)
      (fun j hj => by
        have h := hcells (j + 1) (by simpa using hj)
        rw [show i + 1 + j = i + (j + 1) by omega]
        simpa using h)
      hrest hw
    refine (hs.trans M h2).cast M ?_
    congr 2
    simp
    omega

end Dag

/-- Reading a cell of the instruction pointer. -/
theorem tape_ptr_cell (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel j : ℕ) (hj : j < X.length) :
    (tape X z regs sel).getD (1 + j) default = X.getD j default := by
  rw [tape, show 1 + j = j + 1 by omega, List.getD_cons_succ, List.append_assoc,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

/-- The left-hand marker. -/
theorem tape_marker (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    (tape X z regs sel).getD 0 default = 1 := rfl

/-! ### The dispatcher at arbitrary depth

The Markov machine has four counting states; other compiled machines have more (Brocard has
six), because the compiler sizes the tower to the longest run of car-descents in the program.
This section is the depth-generic version of `dispatch_walk`/`dispatch_turn`/`dispatch_full`:
a tower `st 0 = continue.0, st 1, …, st d` in which every `st i` reading `1` returns to `st 0`
and stepping left, `st i` reading `0` advances to `st (i+1)` for `i < d`, and `st d` reading `0`
turns round into the root.
-/

section DispatchD

variable {n : ℕ} (M : Machine n 2)

/-- A dispatch tower of depth `d`. -/
structure DTower (d : ℕ) where
  st : ℕ → Fin n
  root : Fin n
  dag : Fin n
  one : ∀ i, i ≤ d → M (st i) 1 = some (st 0, ⟨Dir.left, 1⟩)
  zero : ∀ i, i < d → M (st i) 0 = some (st (i + 1), ⟨Dir.left, 0⟩)
  turn : M (st d) 0 = some (root, ⟨Dir.right, 0⟩)
  rgap : M root 0 = some (root, ⟨Dir.right, 0⟩)
  rmark : M root 1 = some (dag, ⟨Dir.right, 1⟩)

/-- `continue.0` writes the `1` back; the other tower states write it back too (row `one`). The
pointer is untouched by the walk. -/
theorem dispatch_walk_d {d : ℕ} (T : DTower M d) (l : List (Fin 2)) :
    ∀ (s i k : ℕ), i < l.length → k ≤ d → s ≤ i →
      (∀ s', s' ≤ s → dcount l k i s' ≤ d) →
      ReachesM M ⟨T.st k, tapeAt l i⟩ ⟨T.st (dcount l k i s), tapeAt l (i - s)⟩ := by
  intro s
  induction s with
  | zero => intro i k _ _ _ _; simpa [dcount] using ReachesM.refl M _
  | succ s ih =>
    intro i k hil hk hsi hsafe
    by_cases hcell : l.getD i default = 1
    · have hstep : ReachesM M ⟨T.st k, tapeAt l i⟩ ⟨T.st 0, tapeAt l (i - 1)⟩ :=
        step_same_left M _ _ l i hil (by omega) (by rw [hcell]; exact T.one k hk)
      have h2 := ih (i - 1) 0 (by omega) (by omega) (by omega)
        (fun s' hs' => by
          have h := hsafe (s' + 1) (by omega)
          rw [dcount, if_pos hcell] at h
          exact h)
      refine (hstep.trans M h2).cast M ?_
      congr 2
      · rw [dcount, if_pos hcell]
      · omega
    · have hc : l.getD i default = 0 := by
        rcases fin2_cases (l.getD i default) with h | h
        · exact h
        · exact absurd h hcell
      have hk1 : k + 1 ≤ d := by
        have h := hsafe 1 (by omega)
        rw [dcount, if_neg hcell, dcount] at h
        exact h
      have hstep : ReachesM M ⟨T.st k, tapeAt l i⟩ ⟨T.st (k + 1), tapeAt l (i - 1)⟩ :=
        step_same_left M _ _ l i hil (by omega) (by rw [hc]; exact T.zero k (by omega))
      have h2 := ih (i - 1) (k + 1) (by omega) hk1 (by omega)
        (fun s' hs' => by
          have h := hsafe (s' + 1) (by omega)
          rw [dcount, if_neg hcell] at h
          exact h)
      refine (hstep.trans M h2).cast M ?_
      congr 2
      · rw [dcount, if_neg hcell]
      · omega

/-- From the marker, in any tower state: over the marker, down the tower on `d+1` blanks, turn,
back to the marker, into the DAG. -/
theorem dispatch_turn_d {d : ℕ} (T : DTower M d) (l : List (Fin 2)) (b k : ℕ) (hb : d + 2 ≤ b)
    (hk : k ≤ d) (hmark : l.getD 0 default = 1) (hl : 0 < l.length) :
    ReachesM M ⟨T.st k, tapeAt (List.replicate b 0 ++ l) b⟩
      ⟨T.dag, tapeAt (List.replicate b 0 ++ l) (b + 1)⟩ := by
  set L := List.replicate b (0 : Fin 2) ++ l with hL
  have hpad : ∀ j, j < b → L.getD j default = 0 := fun j hj => getD_replicate_append b 0 l j hj
  have hm : L.getD b default = 1 := by
    have h := getD_append_add (List.replicate b (0 : Fin 2)) l 0
    simp only [List.length_replicate, Nat.add_zero] at h
    rw [hL, h]; exact hmark
  have hlen : b < L.length := by simp [hL]; omega
  -- over the marker into `st 0`
  have s0 : ReachesM M ⟨T.st k, tapeAt L b⟩ ⟨T.st 0, tapeAt L (b - 1)⟩ :=
    step_same_left M _ _ L b hlen (by omega) (by rw [hm]; exact T.one k hk)
  -- down the tower: after `j` blanks we are in `st j` at `b - 1 - j`
  have down : ∀ j, j ≤ d → ReachesM M ⟨T.st 0, tapeAt L (b - 1)⟩ ⟨T.st j, tapeAt L (b - 1 - j)⟩ := by
    intro j
    induction j with
    | zero => intro _; simpa using ReachesM.refl M _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : ReachesM M ⟨T.st j, tapeAt L (b - 1 - j)⟩ ⟨T.st (j + 1), tapeAt L (b - 1 - (j + 1))⟩ := by
        have := step_same_left M _ _ L (b - 1 - j) (by omega) (by omega)
          (by rw [hpad (b - 1 - j) (by omega)]; exact T.zero j (by omega))
        rw [show b - 1 - j - 1 = b - 1 - (j + 1) by omega] at this
        exact this
      exact h1.trans M h2
  have s1 := down d (le_refl d)
  -- turn round
  have s2 : ReachesM M ⟨T.st d, tapeAt L (b - 1 - d)⟩ ⟨T.root, tapeAt L (b - 1 - d + 1)⟩ :=
    step_same_right M _ _ L (b - 1 - d) (by omega) (by rw [hpad _ (by omega)]; exact T.turn)
  -- back to the marker over `d + 1` blanks... the cells `b-1-d+1 .. b-1` are blanks (d of them)
  have s3 := scan_right M T.root L d (b - 1 - d + 1) (by omega)
    (fun j hj hj' => by rw [hpad j (by omega)]; exact T.rgap)
  have s4 : ReachesM M ⟨T.root, tapeAt L b⟩ ⟨T.dag, tapeAt L (b + 1)⟩ :=
    step_same_right M _ _ L b hlen (by rw [hm]; exact T.rmark)
  rw [show b - 1 - d + 1 + d = b by omega] at s3
  exact (((s0.trans M s1).trans M s2).trans M s3).trans M s4

/-- **Dispatch at depth `d`, end to end.** -/
theorem dispatch_full_d {d : ℕ} (T : DTower M d) (l : List (Fin 2)) (b i : ℕ) (hb : d + 2 ≤ b)
    (hlen : b + i < (List.replicate b (0 : Fin 2) ++ l).length)
    (hmark : l.getD 0 default = 1) (hl0 : 0 < l.length)
    (hsafe : ∀ s', s' ≤ i → dcount (List.replicate b (0 : Fin 2) ++ l) 0 (b + i) s' ≤ d) :
    ReachesM M ⟨T.st 0, tapeAt (List.replicate b 0 ++ l) (b + i)⟩
      ⟨T.dag, tapeAt (List.replicate b 0 ++ l) (b + 1)⟩ := by
  have h1 := dispatch_walk_d M T (List.replicate b 0 ++ l) i (b + i) 0 hlen (by omega) (by omega) hsafe
  have hk := hsafe i (le_refl i)
  have h2 := dispatch_turn_d M T l b _ hb hk hmark hl0
  refine (h1.cast M ?_).trans M h2
  congr 2
  omega

end DispatchD

/-! ### Deciding the cycle hypotheses

The cycle theorems ask three things of the pointer: that the DAG walk along it is transparent,
where it ends, and that the dispatcher's counter never fires along it. All three are facts about
the fixed table and a fixed pointer, so all three should be dischargeable by evaluation. This
section makes them so.
-/

section Decide

variable {n : ℕ} (M : Machine n 2)

/-- `DagPath`, as a computation. -/
def dagPathB : Fin n → List (Fin 2) → Bool
  | _, [] => true
  | q, b :: p =>
      match M q b with
      | some (q', st) => decide (st.move = Dir.right) && decide (st.write = b) && dagPathB q' p
      | none => false

theorem dagPath_of_B : ∀ (q : Fin n) (p : List (Fin 2)), dagPathB M q p = true → DagPath M q p := by
  intro q p
  induction p generalizing q with
  | nil => intro _; trivial
  | cons b p ih =>
    intro h
    simp only [dagPathB] at h
    cases hrow : M q b with
    | none => rw [hrow] at h; exact absurd h (by simp)
    | some c =>
      obtain ⟨q', d, w⟩ := c
      rw [hrow] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hd, hw⟩, hrest⟩ := h
      refine ⟨q', ?_, ih q' hrest⟩
      simp only [Transparent, hrow]
      subst hd hw
      rfl

/-- The dispatcher's counter along the pointer alone, walked from its last cell. -/
def IPSafe (X : List (Fin 2)) : Prop :=
  ∀ s', s' ≤ X.length → dcount X 0 (X.length - 1) s' < 5

instance (X : List (Fin 2)) : Decidable (IPSafe X) := by
  unfold IPSafe
  infer_instance

/-- The dispatcher reads only the pointer on its way home, so its counter on the padded tape is
its counter on the pointer. -/
theorem dcount_tape (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel b : ℕ) :
    ∀ (s' t k : ℕ), t + s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2) ++ tape X z regs sel) k (b + X.length - t) s'
        = dcount X k (X.length - 1 - t) s' := by
  intro s'
  induction s' with
  | zero => intros; rfl
  | succ s ih =>
    intro t k hts
    have hcell : (List.replicate b (0 : Fin 2) ++ tape X z regs sel).getD (b + X.length - t) default
        = X.getD (X.length - 1 - t) default := by
      rw [show b + X.length - t = (List.replicate b (0 : Fin 2)).length + (1 + (X.length - 1 - t))
          by simp; omega, getD_append_add, tape_ptr_cell _ _ _ _ _ (by omega)]
    simp only [dcount, hcell]
    rw [show b + X.length - t - 1 = b + X.length - (t + 1) by omega,
      show X.length - 1 - t - 1 = X.length - 1 - (t + 1) by omega]
    exact ih (t + 1) _ (by omega)

/-- `IPSafe X` is exactly the `hsafe` the cycle theorems ask for. -/
theorem hsafe_of_IPSafe (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel b : ℕ) (h : IPSafe X) :
    ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2) ++ tape X z regs sel) 0 (b + X.length) s' < 5 := by
  intro s' hs
  have := dcount_tape X z regs sel b s' 0 0 (by omega)
  simp only [Nat.sub_zero] at this
  rw [this]
  exact h s' hs

/-- The counter never looks past the end of the region it walks. -/
theorem dcount_append (X Y : List (Fin 2)) :
    ∀ (s' t k : ℕ), t + s' ≤ X.length →
      dcount (X ++ Y) k (X.length - 1 - t) s' = dcount X k (X.length - 1 - t) s' := by
  intro s'
  induction s' with
  | zero => intros; rfl
  | succ s ih =>
    intro t k hts
    have hcell : (X ++ Y).getD (X.length - 1 - t) default = X.getD (X.length - 1 - t) default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    simp only [dcount, hcell]
    rw [show X.length - 1 - t - 1 = X.length - 1 - (t + 1) by omega]
    exact ih (t + 1) _ (by omega)

/-- **The `hsafe` of every cycle theorem, from `IPSafe` of the pointer's prefix.** After an
operation the pointer is `X ++ [1]` and the head sits on `X`'s last cell; the dispatcher walks
`X` home, and the trailing `1` is never read. -/
theorem hsafe_cycle (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel b : ℕ) (h : IPSafe X) :
    ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) z regs sel) 0 (b + X.length) s'
        < 5 := by
  intro s' hs
  have h1 := dcount_tape (X ++ [1]) z regs sel b s' 1 0 (by simp; omega)
  have e1 : b + (X ++ [1]).length - 1 = b + X.length := by simp
  have e2 : (X ++ [1]).length - 1 - 1 = X.length - 1 - 0 := by simp
  rw [e1, e2] at h1
  rw [h1, dcount_append X [1] s' 0 0 (by omega)]
  simpa using h s' hs

/-- `IPSafe` at depth `d`: the counter never exceeds `d` along the pointer. -/
def IPSafeD (d : ℕ) (X : List (Fin 2)) : Prop :=
  ∀ s', s' ≤ X.length → dcount X 0 (X.length - 1) s' ≤ d

instance (d : ℕ) (X : List (Fin 2)) : Decidable (IPSafeD d X) := by
  unfold IPSafeD
  infer_instance

theorem hsafe_of_IPSafeD (d : ℕ) (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel b : ℕ)
    (h : IPSafeD d X) :
    ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2) ++ tape X z regs sel) 0 (b + X.length) s' ≤ d := by
  intro s' hs
  have := dcount_tape X z regs sel b s' 0 0 (by omega)
  simp only [Nat.sub_zero] at this
  rw [this]
  exact h s' hs

theorem hsafe_cycle_d (d : ℕ) (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel b : ℕ)
    (h : IPSafeD d X) :
    ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) z regs sel) 0 (b + X.length) s'
        ≤ d := by
  intro s' hs
  have h1 := dcount_tape (X ++ [1]) z regs sel b s' 1 0 (by simp; omega)
  have e1 : b + (X ++ [1]).length - 1 = b + X.length := by simp
  have e2 : (X ++ [1]).length - 1 - 1 = X.length - 1 - 0 := by simp
  rw [e1, e2] at h1
  rw [h1, dcount_append X [1] s' 0 0 (by omega)]
  simpa using h s' hs

end Decide

/-! ### Entering an instruction

The DAG walk ends on the first blank past the pointer. The node there takes its car branch:
writes the `0` back — which *is* the descent, extending the pointer — and steps right into the
framework state. So the operation begins with the pointer one longer and the gap one shorter,
which is exactly the shape `sel_run`, `inc_run` and `decnz_*_run` expect.
-/

section Enter

variable {n : ℕ} (M : Machine n 2)

/-- Extending the pointer by a car-descent is taking a cell from the gap. -/
theorem tape_descend (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (hz : 1 ≤ z) :
    tape (descend X) (z - 1) regs sel = tape X z regs sel := by
  rw [descend, tape_trailing_zero]
  congr 1
  omega

/-- Several car-descents in a row: the pointer grows into the gap, cell for cell. This is the
tape-level content of "execution walks to the leftmost leaf" — past the pointer the tape is
blank, so every fresh read takes the car. -/
theorem tape_descend_many (X : List (Fin 2)) (k z : ℕ) (regs : List ℕ) (sel : ℕ) (hk : k ≤ z) :
    tape (X ++ List.replicate k 0) (z - k) regs sel = tape X z regs sel := by
  simp only [tape, List.append_assoc]
  rw [← List.append_assoc (List.replicate k 0), ← List.replicate_add, Nat.add_sub_cancel' hk]

/-- **The step from the decision DAG into a register operation.** -/
theorem enter_instruction (q qop : Fin n) (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ)
    (hz : 1 ≤ z) (hq : M q 0 = some (qop, ⟨Dir.right, 0⟩)) :
    ReachesM M ⟨q, tapeAt (tape X z regs sel) (1 + X.length)⟩
      ⟨qop, tapeAt (tape (descend X) (z - 1) regs sel) (1 + (descend X).length)⟩ := by
  have hcell : (tape X z regs sel).getD (1 + X.length) default = 0 :=
    tape_gap_zero X z regs sel _ (le_refl _) (by omega)
  have hlt : 1 + X.length < (tape X z regs sel).length := by
    rw [tape_length]
    have : 0 < (regfile regs sel).length + z := by omega
    omega
  have h := step_same_right M q qop (tape X z regs sel) (1 + X.length) hlt
    (by rw [hcell]; exact hq)
  rw [tape_descend X z regs sel hz]
  refine h.cast M ?_
  congr 2
  simp [descend]
  omega

end Enter

/-! ### The obligations

Each is a run of the shared framework between two `cfg`s, so they speak about any TMBuilder
machine; the per-problem decision DAG plays no part.
-/

section Obligations

variable {n : ℕ} (M : Machine n 2)

/-- **SEL**: the selection moves one register left. -/
def SelSpec (sel_state root : Fin n) : Prop :=
  ∀ ip z regs sel, 0 < sel → sel ≤ regs.length → 2 ≤ z →
    ReachesM M (cfg sel_state ip z regs sel) (cfg root (breakIP 0 ip) z regs (sel - 1))

/-- **INC**: the selected register grows by one; the selection is cleared. -/
def IncSpec (inc_state root : Fin n) : Prop :=
  ∀ ip z regs sel, sel < regs.length → 3 ≤ z →
    ReachesM M (cfg inc_state ip z regs sel)
      (cfg root (breakIP 0 ip) z (regs.set sel (regs.getD sel 0 + 1)) regs.length)

/-- **DECNZ** on a non-zero register: decrement. The file shifts one cell right, so the gap
loses a cell and the instruction pointer gains that much room. -/
def DecnzPosSpec (dec_state root : Fin n) : Prop :=
  ∀ ip z regs sel, sel < regs.length → 2 ≤ z → 0 < regs.getD sel 0 →
    ReachesM M (cfg dec_state ip z regs sel)
      (cfg root (breakIP 0 ip) (z - 1) (regs.set sel (regs.getD sel 0 - 1)) regs.length)

/-- **DECNZ** on a zero register: no decrement, and one extra level is broken — the `if`. -/
def DecnzZeroSpec (dec_state root : Fin n) : Prop :=
  ∀ ip z regs sel, sel < regs.length → 2 ≤ z → regs.getD sel 0 = 0 →
    ReachesM M (cfg dec_state ip z regs sel) (cfg root (breakIP 1 ip) (z - 1) regs regs.length)

end Obligations

end Framework
end Multi
