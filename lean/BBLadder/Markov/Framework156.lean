import BBLadder.Core.Framework
import BBLadder.Markov.Machine156

/-!
# The framework lemmas, on the 156-state Markov machine

`Core/Framework.lean` proves things about *any* TMBuilder machine, given its transition facts as
hypotheses. This file supplies those facts for the 156-state Markov machine — the one on the
ladder — by evaluating its table, and instantiates what is proved so far.

State indices come from `M156.stateNames`, which the generator emits alongside the table:

| index | name | | index | name |
|---|---|---|---|---|
| 7 | `1.decnz` | | 19 | `1.sel` |
| 8 | `1.decnz.b` | | 20 | `1.sel.b` |
| 15 | `1.inc` | | 25 | `2.ret1` |
| 16 | `1.inc.b` | | 55 | `5.root` |

The transition facts below are what tie the abstract framework to this concrete machine: each
one checks a single row of the generated table. They use `native_decide`, because the table is
parsed from a string at elaboration time and the kernel will not reduce that — the same reason
`Machine73.lean` does, so this adds no axiom the verified 73×11 result did not already use.
-/

namespace BBLadder.Markov.F156

open Multi Multi.Framework M156 Turing

/-- `1.sel`, where a `SEL` begins. -/
def sel : Fin n := ⟨19, by decide⟩
/-- `1.sel.b`, which skips the rest of the gap. -/
def selB : Fin n := ⟨20, by decide⟩
/-- `1.inc`, where an `INC` begins. -/
def inc : Fin n := ⟨15, by decide⟩
/-- `1.inc.b`, which skips the rest of the gap. -/
def incB : Fin n := ⟨16, by decide⟩
/-- `1.decnz`, where a `DECNZ` begins. -/
def dec : Fin n := ⟨7, by decide⟩
/-- `1.decnz.b`, which skips the rest of the gap. -/
def decB : Fin n := ⟨8, by decide⟩
/-- `1.decnz.c`, crossing a register run while sliding it right. -/
def decC : Fin n := ⟨9, by decide⟩
/-- `1.decnz.d`, moving the separator on. -/
def decD : Fin n := ⟨10, by decide⟩
/-- `1.decnz.e`, crossing the selected register. -/
def decE : Fin n := ⟨11, by decide⟩
/-- `1.decnz` read on a 1 — Wade's `1.decnz.f`: step back over the register's last cell. -/
def decF : Fin n := ⟨7, by decide⟩
/-- `1.decnz.g`, the zero test. -/
def decG : Fin n := ⟨12, by decide⟩
/-- `1.decnz.h`, the decrement and the left shift. -/
def decH : Fin n := ⟨13, by decide⟩
/-- `1.decnz.i`, checking for the end of the file. -/
def decI : Fin n := ⟨14, by decide⟩
/-- `2.ret2`, the alternate return taken when the register was zero. -/
def ret2 : Fin n := ⟨28, by decide⟩
/-- `2.ret2.1`. -/
def ret2a : Fin n := ⟨29, by decide⟩
/-- `2.ret2.2`. -/
def ret2b : Fin n := ⟨30, by decide⟩
/-- `6.break.1`, one level further than `break.0` — this is what makes `decnz` an `if`. -/
def brk1 : Fin n := ⟨57, by decide⟩
/-- `1.inc.c`, crossing a register run. -/
def incC : Fin n := ⟨17, by decide⟩
/-- `1.inc.d`, inspecting the cell after a separator. -/
def incD : Fin n := ⟨18, by decide⟩
/-- `1.sel.c`, crossing a register run. -/
def selC : Fin n := ⟨21, by decide⟩
/-- `1.sel.d`, inspecting the cell after a separator. -/
def selD : Fin n := ⟨22, by decide⟩
/-- `1.sel.e`, which flips the marker cell. -/
def selE : Fin n := ⟨23, by decide⟩
/-- `1.sel.f`, walking back left over the run. -/
def selF : Fin n := ⟨24, by decide⟩
/-- `2.ret1`, the walk home shared by `SEL` and `INC`. -/
def ret1 : Fin n := ⟨25, by decide⟩
/-- `2.ret1.1`, checking for a second blank. -/
def ret1a : Fin n := ⟨26, by decide⟩
/-- `2.ret1.2`, crossing the gap back to the pointer. -/
def ret1b : Fin n := ⟨27, by decide⟩
/-- `6.break.0`, the pointer surgery. -/
def brk0 : Fin n := ⟨56, by decide⟩
/-- `6.continue.0`, the walk back to the dispatcher. -/
def cont0 : Fin n := ⟨61, by decide⟩
/-- `4.dispatch.1` … `.4`, which count the blanks that mark the pointer's start. -/
def disp1 : Fin n := ⟨51, by decide⟩
def disp2 : Fin n := ⟨52, by decide⟩
def disp3 : Fin n := ⟨53, by decide⟩
def disp4 : Fin n := ⟨54, by decide⟩
/-- `main().0`, the root of the decision DAG. -/
def dag0 : Fin n := ⟨75, by decide⟩
/-- `5.root`, where the dispatcher restarts. -/
def root : Fin n := ⟨55, by decide⟩

/-! ### The transition facts, read off the generated table -/

theorem sel_mark : machine sel 0 = some (selB, ⟨Dir.right, 1⟩) := by native_decide
theorem selB_skip : machine selB 0 = some (selB, ⟨Dir.right, 0⟩) := by native_decide
theorem inc_mark : machine inc 0 = some (incB, ⟨Dir.right, 1⟩) := by native_decide
theorem incB_skip : machine incB 0 = some (incB, ⟨Dir.right, 0⟩) := by native_decide
theorem dec_mark : machine dec 0 = some (decB, ⟨Dir.right, 1⟩) := by native_decide
theorem decB_skip : machine decB 0 = some (decB, ⟨Dir.right, 0⟩) := by native_decide

theorem selB_enter : machine selB 1 = some (selC, ⟨Dir.right, 1⟩) := by native_decide
theorem selC_run : machine selC 1 = some (selC, ⟨Dir.right, 1⟩) := by native_decide
theorem selC_sep : machine selC 0 = some (selD, ⟨Dir.right, 0⟩) := by native_decide
theorem selD_more : machine selD 1 = some (selC, ⟨Dir.right, 1⟩) := by native_decide
theorem selD_mark : machine selD 0 = some (selE, ⟨Dir.left, 0⟩) := by native_decide

theorem incB_enter : machine incB 1 = some (incC, ⟨Dir.right, 1⟩) := by native_decide
theorem incC_run : machine incC 1 = some (incC, ⟨Dir.right, 1⟩) := by native_decide
theorem incC_sep : machine incC 0 = some (incD, ⟨Dir.right, 0⟩) := by native_decide
theorem incD_more : machine incD 1 = some (incC, ⟨Dir.right, 1⟩) := by native_decide
/-- The one step that distinguishes `INC`: a 1 is written into the *second* cell of the `00`,
which lengthens the selected register's run and clears the marker. -/
theorem incD_bump : machine incD 0 = some (ret1, ⟨Dir.left, 1⟩) := by native_decide

/-- `1.decnz.b` differs from `1.sel.b` and `1.inc.b`: on reaching the register file's first `1`
it *erases* it. That is the first half of sliding `REG BLOCK 1` right — the register loses a
cell at the front and regains one at the back when its separator is converted. -/
theorem decB_erase : machine decB 1 = some (decC, ⟨Dir.right, 0⟩) := by native_decide
theorem decC_run : machine decC 1 = some (decC, ⟨Dir.right, 1⟩) := by native_decide
theorem decC_sep : machine decC 0 = some (decD, ⟨Dir.right, 1⟩) := by native_decide
theorem decD_more : machine decD 1 = some (decC, ⟨Dir.right, 0⟩) := by native_decide
theorem decD_mark : machine decD 0 = some (decE, ⟨Dir.right, 0⟩) := by native_decide
theorem decE_run : machine decE 1 = some (decE, ⟨Dir.right, 1⟩) := by native_decide
theorem decE_end : machine decE 0 = some (decF, ⟨Dir.left, 0⟩) := by native_decide
theorem decF_back : machine decF 1 = some (decG, ⟨Dir.left, 1⟩) := by native_decide
/-- The zero test failing: the register had a single cell, so the machine takes the alternate
return, which breaks one extra level. -/
theorem decG_zero : machine decG 0 = some (ret2, ⟨Dir.left, 0⟩) := by native_decide
theorem decG_pos : machine decG 1 = some (decH, ⟨Dir.right, 1⟩) := by native_decide
theorem decH_erase : machine decH 1 = some (decH, ⟨Dir.right, 0⟩) := by native_decide
theorem decH_extend : machine decH 0 = some (decI, ⟨Dir.right, 1⟩) := by native_decide
theorem decI_more : machine decI 1 = some (decE, ⟨Dir.right, 1⟩) := by native_decide
theorem decI_end : machine decI 0 = some (sel, ⟨Dir.left, 0⟩) := by native_decide
theorem sel_erase : machine sel 1 = some (ret1, ⟨Dir.left, 0⟩) := by native_decide

/-- `6.continue.1`, the loop back-edge. -/
def cont1 : Fin n := ⟨62, by decide⟩
theorem cont1_erase : machine cont1 1 = some (cont0, ⟨Dir.left, 0⟩) := by native_decide
theorem cont1_skip : machine cont1 0 = some (cont1, ⟨Dir.left, 0⟩) := by native_decide

/-- `6.break.2 … 6.break.4`. -/
def brk2 : Fin n := ⟨58, by decide⟩
def brk3 : Fin n := ⟨59, by decide⟩
def brk4 : Fin n := ⟨60, by decide⟩
/-- The break states as a tower indexed by level. -/
def brkSt : ℕ → Fin n
  | 0 => brk0 | 1 => brk1 | 2 => brk2 | 3 => brk3 | _ => brk4

theorem brk_erase_all : ∀ i, i ≤ 4 → machine (brkSt i) 1 = some (brkSt i, ⟨Dir.left, 0⟩) := by
  intro i hi
  interval_cases i <;> native_decide
theorem brk_drop_all : ∀ i, i < 4 → machine (brkSt (i + 1)) 0 = some (brkSt i, ⟨Dir.left, 0⟩) := by
  intro i hi
  interval_cases i <;> native_decide

theorem cont0_run : machine cont0 1 = some (cont0, ⟨Dir.left, 1⟩) := by native_decide
theorem cont0_gap : machine cont0 0 = some (disp1, ⟨Dir.left, 0⟩) := by native_decide
theorem disp1_gap : machine disp1 0 = some (disp2, ⟨Dir.left, 0⟩) := by native_decide
theorem disp2_gap : machine disp2 0 = some (disp3, ⟨Dir.left, 0⟩) := by native_decide
theorem disp3_gap : machine disp3 0 = some (disp4, ⟨Dir.left, 0⟩) := by native_decide
theorem disp4_turn : machine disp4 0 = some (root, ⟨Dir.right, 0⟩) := by native_decide
theorem root_gap : machine root 0 = some (root, ⟨Dir.right, 0⟩) := by native_decide
/-- The marker is where the dispatcher hands over to the decision DAG. -/
theorem root_mark : machine root 1 = some (dag0, ⟨Dir.right, 1⟩) := by native_decide

theorem disp1_more : machine disp1 1 = some (cont0, ⟨Dir.left, 1⟩) := by native_decide
theorem disp2_more : machine disp2 1 = some (cont0, ⟨Dir.left, 1⟩) := by native_decide
theorem disp3_more : machine disp3 1 = some (cont0, ⟨Dir.left, 1⟩) := by native_decide
theorem disp4_more : machine disp4 1 = some (cont0, ⟨Dir.left, 1⟩) := by native_decide

theorem ret2_run : machine ret2 1 = some (ret2, ⟨Dir.left, 1⟩) := by native_decide
theorem ret2_sep : machine ret2 0 = some (ret2a, ⟨Dir.left, 0⟩) := by native_decide
theorem ret2a_more : machine ret2a 1 = some (ret2, ⟨Dir.left, 1⟩) := by native_decide
theorem ret2a_gap : machine ret2a 0 = some (ret2b, ⟨Dir.left, 0⟩) := by native_decide
theorem ret2b_gap : machine ret2b 0 = some (ret2b, ⟨Dir.left, 0⟩) := by native_decide
theorem ret2b_mark : machine ret2b 1 = some (brk1, ⟨Dir.left, 0⟩) := by native_decide

theorem selE_flip : machine selE 0 = some (selF, ⟨Dir.left, 1⟩) := by native_decide
theorem selE_done : machine selE 1 = some (ret1, ⟨Dir.left, 0⟩) := by native_decide
theorem selF_back : machine selF 1 = some (selF, ⟨Dir.left, 1⟩) := by native_decide
theorem selF_turn : machine selF 0 = some (selE, ⟨Dir.right, 0⟩) := by native_decide

theorem ret1_run : machine ret1 1 = some (ret1, ⟨Dir.left, 1⟩) := by native_decide
theorem ret1_sep : machine ret1 0 = some (ret1a, ⟨Dir.left, 0⟩) := by native_decide
theorem ret1a_more : machine ret1a 1 = some (ret1, ⟨Dir.left, 1⟩) := by native_decide
theorem ret1a_gap : machine ret1a 0 = some (ret1b, ⟨Dir.left, 0⟩) := by native_decide
theorem ret1b_gap : machine ret1b 0 = some (ret1b, ⟨Dir.left, 0⟩) := by native_decide
theorem ret1b_mark : machine ret1b 1 = some (brk0, ⟨Dir.left, 0⟩) := by native_decide

theorem brk0_flip : machine brk0 0 = some (cont0, ⟨Dir.left, 1⟩) := by native_decide

/-- The whole break tower of this machine, `break.0` to `break.4`. -/
def tower : BreakTower machine 4 :=
  { st := brkSt, qc := cont0, erase := brk_erase_all, drop := brk_drop_all, flip := brk0_flip }

theorem brk0_erase : machine brk0 1 = some (brk0, ⟨Dir.left, 0⟩) := by native_decide
theorem brk1_erase : machine brk1 1 = some (brk1, ⟨Dir.left, 0⟩) := by native_decide
/-- The extra level: `break.1` erases the car-bit outright instead of flipping it, so execution
resumes one level further out. This single row is what makes a failing `decnz` a conditional. -/
theorem brk1_down : machine brk1 0 = some (brk0, ⟨Dir.left, 0⟩) := by native_decide

/-! ### What follows

All three register operations open the same way: mark the end of the instruction pointer, then
cross the gap onto the first cell of the register file. Note the pointer in the result — the
mark has become part of it, which is precisely what `breakIP` erases on the way home.
-/

theorem sel_opens (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (s : ℕ) (hz : 0 < z) :
    ReachesM machine (cfg sel ip z regs s)
      ⟨selB, tapeAt (tape (ip ++ [1]) (z - 1) regs s) (1 + ip.length + z)⟩ :=
  mark_and_cross_gap machine sel selB sel_mark selB_skip ip z regs s hz

theorem inc_opens (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (s : ℕ) (hz : 0 < z) :
    ReachesM machine (cfg inc ip z regs s)
      ⟨incB, tapeAt (tape (ip ++ [1]) (z - 1) regs s) (1 + ip.length + z)⟩ :=
  mark_and_cross_gap machine inc incB inc_mark incB_skip ip z regs s hz

theorem dec_opens (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (s : ℕ) (hz : 0 < z) :
    ReachesM machine (cfg dec ip z regs s)
      ⟨decB, tapeAt (tape (ip ++ [1]) (z - 1) regs s) (1 + ip.length + z)⟩ :=
  mark_and_cross_gap machine dec decB dec_mark decB_skip ip z regs s hz

/-! ### The marker scan, on this machine

`scan_one_register` consumes one register of `REG BLOCK 1`; `scan_to_marker` stops on the first
cell of the `00`, which is the cell `SEL` then flips. Together they are the whole outward walk,
with only the iteration over the block left to assemble.
-/

theorem sel_scan_register (l : List (Fin 2)) (i m : ℕ) (hlen : i + m + 2 ≤ l.length)
    (hrun : ∀ j, i ≤ j → j < i + m → l.getD j default = 1)
    (hsep : l.getD (i + m) default = 0)
    (hnext : l.getD (i + m + 1) default = 1) :
    ReachesM machine ⟨selC, tapeAt l i⟩ ⟨selC, tapeAt l (i + m + 2)⟩ :=
  scan_one_register machine selC selD selC_run selC_sep selD_more l i m hlen hrun hsep hnext

theorem sel_scan_to_marker (l : List (Fin 2)) (i m : ℕ) (hlen : i + m + 2 ≤ l.length)
    (hrun : ∀ j, i ≤ j → j < i + m → l.getD j default = 1)
    (hsep : l.getD (i + m) default = 0)
    (hmark : l.getD (i + m + 1) default = 0) :
    ReachesM machine ⟨selC, tapeAt l i⟩ ⟨selE, tapeAt l (i + m)⟩ :=
  scan_to_marker machine selC selD selE selC_run selC_sep selD_mark l i m hlen hrun hsep hmark

/-- **The whole outward walk of `SEL` on this machine.** Given a tape whose suffix from `F` is
the registers before the selected one followed by the `00`, the scan crosses them all and stops
on the marker's first cell — the one `SEL` flips. -/
theorem sel_scan_block (rest : List (Fin 2)) (pre : List ℕ) (l : List (Fin 2)) (F : ℕ)
    (hpre : pre ≠ []) (hdrop : l.drop F = regfileNS pre ++ 0 :: 0 :: rest)
    (hlen : F + (regfileNS pre).length + 2 ≤ l.length) :
    ReachesM machine ⟨selC, tapeAt l (F + 2)⟩ ⟨selE, tapeAt l (F + (regfileNS pre).length)⟩ :=
  scan_block machine selC selD selE selC_run selC_sep selD_more selD_mark rest pre l F
    hpre hdrop hlen

/-- **The turn-around of `SEL` on this machine.** The marker cell becomes a 1, the run's first
cell becomes a 0 — the selection has moved one register left with the value intact — and the
machine leaves for home in `2.ret1`. -/
theorem sel_turn (l : List (Fin 2)) (p u : ℕ) (hp : p < l.length) (hu : u + 2 ≤ p)
    (hmark : l.getD p default = 0)
    (hrun : ∀ j, p - (u + 1) ≤ j → j < p → l.getD j default = 1)
    (hsep : l.getD (p - (u + 2)) default = 0) :
    ReachesM machine ⟨selE, tapeAt l p⟩
      ⟨ret1, tapeAt ((l.set p 1).set (p - (u + 1)) 0) (p - (u + 2))⟩ :=
  sel_flips machine selE selF ret1 selE_flip selE_done selF_back selF_turn l p u hp hu
    hmark hrun hsep

/-! ### The walk home, on this machine -/

theorem home_register (l : List (Fin 2)) (i v : ℕ) (hi : i < l.length) (hv : v + 2 ≤ i)
    (hsep : l.getD i default = 0)
    (hrun : ∀ j, i - (v + 1) ≤ j → j < i → l.getD j default = 1) :
    ReachesM machine ⟨ret1, tapeAt l i⟩ ⟨ret1, tapeAt l (i - (v + 2))⟩ :=
  home_one_register machine ret1 ret1a ret1_run ret1_sep ret1a_more l i v hi hv hsep hrun

theorem home_gap (l : List (Fin 2)) (i : ℕ) (hi : i < l.length) (h2 : 2 ≤ i)
    (hsep : l.getD i default = 0) (hgap : l.getD (i - 1) default = 0) :
    ReachesM machine ⟨ret1, tapeAt l i⟩ ⟨ret1b, tapeAt l (i - 2)⟩ :=
  home_to_gap machine ret1 ret1a ret1b ret1_sep ret1a_gap l i hi h2 hsep hgap

/-- Crossing the gap erases the end-of-pointer mark and enters `6.break.0`, so the pointer the
break walk sees is the one the operation started from. -/
theorem home_mark (l : List (Fin 2)) (i g : ℕ) (hi : i < l.length) (hg : g + 1 ≤ i)
    (hgap : ∀ j, i - g < j → j ≤ i → l.getD j default = 0)
    (hmark : l.getD (i - g) default = 1) :
    ReachesM machine ⟨ret1b, tapeAt l i⟩ ⟨brk0, tapeAt (l.set (i - g) 0) (i - g - 1)⟩ :=
  home_cross_gap machine ret1b brk0 ret1b_gap ret1b_mark l i g hi hg hgap hmark

/-- **The whole homeward walk of `SEL` on this machine.** From the separator just past `blk`,
the machine crosses every register of `blk` and lands on the file's first separator. -/
theorem home_block_run (tail : List (Fin 2)) (blk : List ℕ) (l : List (Fin 2)) (F : ℕ)
    (hdrop : l.drop F = regfileNS blk ++ 0 :: tail)
    (hlen : F + (regfileNS blk).length < l.length) :
    ReachesM machine ⟨ret1, tapeAt l (F + (regfileNS blk).length)⟩ ⟨ret1, tapeAt l F⟩ :=
  home_block machine ret1 ret1a ret1_run ret1_sep ret1a_more tail blk l F hdrop hlen

/-- **`break.0` in full, on this machine.** Erase the trailing cdr-descents and flip the
car-bit below them — literally `breakIP 0` applied to the pointer, with the register file
untouched and the gap grown by exactly the number of cells erased. -/
theorem brk_run (X : List (Fin 2)) (m z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM machine
      ⟨brk0, tapeAt (tape (descend X ++ List.replicate m 1) z regs sel) (X.length + 1 + m)⟩
      ⟨cont0, tapeAt (tape (breakIP 0 (descend X ++ List.replicate m 1)) (z + m) regs sel)
        X.length⟩ :=
  break_run machine brk0 cont0 brk0_erase brk0_flip X m z regs sel

/-- **The sibling step on this machine.** `break.0` flips a car-descent into a cdr-descent:
the car is finished, the cdr runs next. This is the sequential composition of the decision DAG,
and by the trace it is 2434 of the 2610 pointer transitions the machine makes. -/
theorem brk_flip (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM machine ⟨brk0, tapeAt (tape (X ++ [0]) z regs sel) (X.length + 1)⟩
      ⟨cont0, tapeAt (tape (X ++ [1]) z regs sel) X.length⟩ :=
  break_flip machine brk0 cont0 brk0_flip X z regs sel

/-! ### Stages one to three, assembled

From `1.sel` to the marker: mark the pointer, cross the gap, step over the file's leading
separator into the first run, then scan the block. The register file enters through
`regfile_split`, which says where the `00` is.
-/

/-- **`SEL` reaches the marker.** With register `sel` selected and at least one register before
it, the machine arrives at `1.sel.e` on the first cell of the `00`. -/
theorem sel_to_marker (ip : List (Fin 2)) (z : ℕ) (pre : List ℕ) (a : ℕ) (post : List ℕ)
    (hpre : pre ≠ []) (hz : 2 ≤ z) :
    ReachesM machine (cfg sel ip z (pre ++ a :: post) pre.length)
      ⟨selE, tapeAt (tape (ip ++ [1]) (z - 1) (pre ++ a :: post) pre.length)
        (1 + ip.length + z + (regfileNS pre).length)⟩ := by
  set regs : List ℕ := pre ++ a :: post with hregs
  set l : List (Fin 2) := tape (ip ++ [1]) (z - 1) regs pre.length with hl
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hne : regs ≠ [] := by cases pre <;> simp [hregs]
  have hsel : pre.length < regs.length := by simp [hregs]
  have hRL : (regfile regs pre.length).length = 2 * regs.length + regs.sum + 1 :=
    regfile_length regs pre.length hsel
  have hRlen : 1 ≤ regs.length := by simp [hregs]; omega
  -- the file, split at the selected register: everything before it, the `00`, then the rest
  have hRsplit : (regfile regs pre.length).length
      = (regfileNS pre).length + 2 + (a + 1) + (regfileNS post).length := by
    rw [hregs, regfile_split pre a post]
    simp [regCells]
    omega
  have hLlen : l.length = ip.length + 1 + (z - 1) + (regfile regs pre.length).length + 1 := by
    rw [hl, tape_length, hIP]
  -- the file's first two cells: a separator, then the first run
  have hcell0 : l.getD (1 + ip.length + z) default = 0 := by
    rw [hl, show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) + 0 by rw [hIP]; omega,
      tape_file_cell]
    exact regfile_head_zero regs pre.length hne
  have hcell1 : l.getD (1 + ip.length + z + 1) default = 1 := by
    rw [hl, show 1 + ip.length + z + 1 = 1 + (ip ++ [1]).length + (z - 1) + 1 by rw [hIP]; omega,
      tape_file_cell]
    exact regfile_second_one regs pre.length hne
      (by cases pre with | nil => exact absurd rfl hpre | cons _ _ => simp)
  -- stage 1: mark the pointer and cross the gap
  have h1 := sel_opens ip z regs pre.length (by omega)
  -- stage 2: over the leading separator and into the first run
  have h2 := step_same_right machine selB selB l (1 + ip.length + z) (by omega)
    (by rw [hcell0]; exact selB_skip)
  have h3 := step_same_right machine selB selC l (1 + ip.length + z + 1) (by omega)
    (by rw [hcell1]; exact selB_enter)
  -- stage 3: scan the block to the marker
  have hdrop : l.drop (1 + ip.length + z)
      = regfileNS pre ++ 0 :: 0 :: (regCells a ++ regfileNS post) := by
    rw [hl, show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) by rw [hIP]; omega,
      tape_drop_file, hregs, regfile_split pre a post]
    simp [List.append_assoc]
  have h4 := sel_scan_block (regCells a ++ regfileNS post) pre l (1 + ip.length + z)
    hpre hdrop (by omega)
  exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-! ### Stages four and five: the flips, and the crossing home

Here the register file actually changes, and `regfile_sel_flip` is what says the two cells the
machine writes are precisely the structural step from selection `sel` to `sel − 1`.
-/

/-- **`SEL` turns around and crosses home.** From the marker the machine flips the two cells —
moving the selection one register left with the value intact — and walks back to the file's
first separator. -/
theorem sel_marker_to_home (ip : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u a : ℕ) (post : List ℕ)
    (hz : 2 ≤ z) :
    ReachesM machine
      ⟨selE, tapeAt (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) (blk.length + 1))
        (1 + ip.length + z + ((regfileNS blk).length + (u + 2)))⟩
      ⟨ret1, tapeAt (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length)
        (1 + ip.length + z + (regfileNS blk).length)⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hshift : ∀ j, 1 + ip.length + z + (regfileNS blk).length + j
      = 1 + (ip ++ [1]).length + (z - 1) + ((regfileNS blk).length + j) := by
    intro j; rw [hIP]; omega
  -- the file, opened at the selected register
  have hfile : regfile (blk ++ u :: a :: post) (blk.length + 1)
      = regfileNS blk ++ ((0 : Fin 2) ::
          (List.replicate (u + 1) 1 ++ (0 :: 0 :: regCells a ++ regfileNS post))) := by
    rw [(regfile_sel_step blk u a post).1]
    simp [regCells, List.append_assoc]
  have hcellB : ∀ j, (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) (blk.length + 1)).getD
      (1 + ip.length + z + (regfileNS blk).length + j) default
      = ((0 : Fin 2) :: (List.replicate (u + 1) 1
          ++ (0 :: 0 :: regCells a ++ regfileNS post))).getD j default := by
    intro j
    rw [hshift j, tape_file_cell, hfile, getD_append_add]
  -- the cell facts `sel_flips` wants
  have hmark : (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) (blk.length + 1)).getD
      (1 + ip.length + z + ((regfileNS blk).length + (u + 2))) default = 0 := by
    rw [show 1 + ip.length + z + ((regfileNS blk).length + (u + 2))
        = 1 + ip.length + z + (regfileNS blk).length + (u + 1 + 1 + 0) by omega,
      hcellB, getD_block_shift]
    simp
  have hsep : (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) (blk.length + 1)).getD
      (1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 2)) default = 0 := by
    rw [show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 2)
        = 1 + ip.length + z + (regfileNS blk).length + 0 by omega, hcellB]
    simp
  have hrun : ∀ j, 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 1) ≤ j →
      j < 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) →
      (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) (blk.length + 1)).getD j default = 1 := by
    intro j hj hj'
    obtain ⟨i, rfl⟩ : ∃ i, j = 1 + ip.length + z + (regfileNS blk).length + i :=
      ⟨j - (1 + ip.length + z + (regfileNS blk).length), by omega⟩
    rw [hcellB i]
    exact getD_block_one (u + 1) i _ (by omega) (by omega)
  have hp : 1 + ip.length + z + ((regfileNS blk).length + (u + 2))
      < (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) (blk.length + 1)).length := by
    rw [tape_length, hIP, hfile]
    simp [regCells]
    omega
  have h1 := sel_turn _ (1 + ip.length + z + ((regfileNS blk).length + (u + 2))) u hp
    (by omega) hmark hrun hsep
  -- the two writes are exactly the structural step
  have hsetR : ∀ (file : List (Fin 2)) (i : ℕ) (b : Fin 2),
      (tapeR (ip ++ [1]) (z - 1) file).set (1 + ip.length + z + i) b
        = tapeR (ip ++ [1]) (z - 1) (file.set i b) := by
    intro file i b
    rw [show 1 + ip.length + z + i = 1 + (ip ++ [1]).length + (z - 1) + i by rw [hIP]; omega,
      tapeR_set]
  have hset :
      (((tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) (blk.length + 1)).set
          (1 + ip.length + z + ((regfileNS blk).length + (u + 2))) 1).set
          (1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 1)) 0)
        = tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length := by
    rw [show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 1)
        = 1 + ip.length + z + ((regfileNS blk).length + 1) by omega,
      tape_eq_tapeR, hsetR, hsetR, tape_eq_tapeR]
    congr 1
    exact regfile_sel_flip blk u a post
  rw [hset] at h1
  refine h1.cast machine ?_
  congr 2
  omega

/-! ### Stages six and seven: home across the file, over the gap, mark erased -/

/-- The walk home for `SEL`, `INC` and a successful `DECNZ`, ending at `6.break.0`. -/
theorem walk_home (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sl : ℕ) (blk : List ℕ)
    (tail : List (Fin 2)) (hfile : regfile regs sl = regfileNS blk ++ 0 :: tail) (hz : 2 ≤ z) :
    ReachesM machine
      ⟨ret1, tapeAt (tape (ip ++ [1]) (z - 1) regs sl)
        (1 + ip.length + z + (regfileNS blk).length)⟩
      ⟨brk0, tapeAt (tape ip z regs sl) ip.length⟩ :=
  walk_home_gen machine ret1 ret1a ret1b brk0 ret1_run ret1_sep ret1a_more ret1a_gap
    ret1b_gap ret1b_mark ip z regs sl blk tail hfile hz

/-- The walk home for a *failing* `DECNZ`, ending at `6.break.1` — one level further, which is
what turns the operation into a conditional. Every step of the walk is otherwise identical. -/
theorem walk_home_fail (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sl : ℕ) (blk : List ℕ)
    (tail : List (Fin 2)) (hfile : regfile regs sl = regfileNS blk ++ 0 :: tail) (hz : 2 ≤ z) :
    ReachesM machine
      ⟨ret2, tapeAt (tape (ip ++ [1]) (z - 1) regs sl)
        (1 + ip.length + z + (regfileNS blk).length)⟩
      ⟨brk1, tapeAt (tape ip z regs sl) ip.length⟩ :=
  walk_home_gen machine ret2 ret2a ret2b brk1 ret2_run ret2_sep ret2a_more ret2a_gap
    ret2b_gap ret2b_mark ip z regs sl blk tail hfile hz

/-- `SEL`'s instance of the walk home. -/
theorem sel_home (ip : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u a : ℕ) (post : List ℕ)
    (hz : 2 ≤ z) :
    ReachesM machine
      ⟨ret1, tapeAt (tape (ip ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length)
        (1 + ip.length + z + (regfileNS blk).length)⟩
      ⟨brk0, tapeAt (tape ip z (blk ++ u :: a :: post) blk.length) ip.length⟩ :=
  walk_home ip z _ _ blk (0 :: regCells u ++ regfileNS (a :: post))
    (by rw [regfile_split blk u (a :: post)]; simp [List.append_assoc]) hz

/-! ### `INC`

Everything but the marker step is shared with `SEL`: the same opening, the same outward scan,
the same walk home, the same `break.0`. `INC` writes a 1 into the second cell of the `00`
instead of turning around, and `regfile_inc_flip` says that is exactly "increment the selected
register and clear the selection".
-/

/-- **`INC` reaches the marker and bumps the register.** -/
theorem inc_to_home (ip : List (Fin 2)) (z : ℕ) (pre : List ℕ) (a : ℕ) (post : List ℕ)
    (hpre : pre ≠ []) (hz : 2 ≤ z) :
    ReachesM machine (cfg inc ip z (pre ++ a :: post) pre.length)
      ⟨ret1, tapeAt (tape (ip ++ [1]) (z - 1) (pre ++ (a + 1) :: post)
        (pre ++ (a + 1) :: post).length) (1 + ip.length + z + (regfileNS pre).length)⟩ := by
  set regs : List ℕ := pre ++ a :: post with hregs
  set l : List (Fin 2) := tape (ip ++ [1]) (z - 1) regs pre.length with hl
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hne : regs ≠ [] := by cases pre <;> simp [hregs]
  have hsel : pre.length < regs.length := by simp [hregs]
  have hRsplit : (regfile regs pre.length).length
      = (regfileNS pre).length + 2 + (a + 1) + (regfileNS post).length := by
    rw [hregs, regfile_split pre a post]
    simp [regCells]
    omega
  have hLlen : l.length = ip.length + 1 + (z - 1) + (regfile regs pre.length).length + 1 := by
    rw [hl, tape_length, hIP]
  -- the opening, identical to SEL's
  have hcell0 : l.getD (1 + ip.length + z) default = 0 := by
    rw [hl, show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) + 0 by rw [hIP]; omega,
      tape_file_cell]
    exact regfile_head_zero regs pre.length hne
  have hcell1 : l.getD (1 + ip.length + z + 1) default = 1 := by
    rw [hl, show 1 + ip.length + z + 1 = 1 + (ip ++ [1]).length + (z - 1) + 1 by rw [hIP]; omega,
      tape_file_cell]
    exact regfile_second_one regs pre.length hne
      (by cases pre with | nil => exact absurd rfl hpre | cons _ _ => simp)
  have h1 := inc_opens ip z regs pre.length (by omega)
  have h2 := step_same_right machine incB incB l (1 + ip.length + z) (by omega)
    (by rw [hcell0]; exact incB_skip)
  have h3 := step_same_right machine incB incC l (1 + ip.length + z + 1) (by omega)
    (by rw [hcell1]; exact incB_enter)
  -- the outward scan, stopping in `1.inc.d` on the second cell of the `00`
  have hdrop : l.drop (1 + ip.length + z)
      = regfileNS pre ++ 0 :: 0 :: (regCells a ++ regfileNS post) := by
    rw [hl, show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) by rw [hIP]; omega,
      tape_drop_file, hregs, regfile_split pre a post]
    simp [List.append_assoc]
  have h4 := scan_block_qd machine incC incD incC_run incC_sep incD_more
    (regCells a ++ regfileNS post) pre l (1 + ip.length + z) hpre hdrop (by omega)
  -- the bump
  have hmark : l.getD (1 + ip.length + z + (regfileNS pre).length + 1) default = 0 := by
    rw [show 1 + ip.length + z + (regfileNS pre).length + 1
        = 1 + ip.length + z + ((regfileNS pre).length + 1) by omega,
      ← getD_drop_add, hdrop, getD_append_add]
    simp
  have h5 := step_write_left machine incD ret1 l
    (1 + ip.length + z + (regfileNS pre).length + 1) (by omega) (by omega) 1
    (by rw [hmark]; exact incD_bump)
  -- the write is exactly "increment, and clear the selection"
  have hset : l.set (1 + ip.length + z + (regfileNS pre).length + 1) 1
      = tape (ip ++ [1]) (z - 1) (pre ++ (a + 1) :: post) (pre ++ (a + 1) :: post).length := by
    rw [hl, tape_eq_tapeR,
      show 1 + ip.length + z + (regfileNS pre).length + 1
        = 1 + (ip ++ [1]).length + (z - 1) + ((regfileNS pre).length + 1) by rw [hIP]; omega,
      tapeR_set, tape_eq_tapeR, regfile_unsel]
    congr 1
    rw [hregs]
    exact regfile_inc_flip pre a post
  rw [hset] at h5
  simp only [Nat.add_sub_cancel] at h5
  exact (((h1.trans machine h2).trans machine h3).trans machine h4).trans machine h5

/-! ### `SEL` with nothing selected

After an `INC` or `DECNZ` nothing is selected, and the next `SEL` must select the *last*
register. There is no `00` in the file for it to find; what it finds is the last register's
trailing separator followed by the first blank of the padding, and it flips those two. So this is
the same operation on the padded tape, with the padding standing in for `a :: post`.
-/

/-- **`SEL` from nothing selected.** Selects the last register; the padding loses one blank. -/
theorem sel_first (ip : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u : ℕ) (hblk : blk ≠ [])
    (hz : 2 ≤ z) (t : ℕ) (ht : 2 ≤ t) :
    ReachesM machine
      ⟨sel, tapeAt (tapeP ip z (blk ++ [u]) (blk ++ [u]).length t) (1 + ip.length)⟩
      ⟨brk0, tapeAt (tapeP ip z (blk ++ [u]) blk.length (t - 1)) ip.length⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hne : blk ++ [u] ≠ [] := by simp
  have hNS : regfileNS (blk ++ [u]) = regfileNS blk ++ (0 :: List.replicate (u + 1) 1) := by
    rw [regfileNS_append]; simp [regfileNS, regCells]
  have hNSlen : (regfileNS (blk ++ [u])).length = (regfileNS blk).length + (u + 2) := by
    rw [hNS]; simp
  have hpad : List.replicate t (0 : Fin 2) = 0 :: 0 :: List.replicate (t - 2) 0 := by
    rw [← List.replicate_succ, ← List.replicate_succ]; congr 1; omega
  set L := tapeP (ip ++ [1]) (z - 1) (blk ++ [u]) (blk ++ [u]).length t with hL
  have hLlen : L.length = ip.length + 1 + (z - 1) + (regfileNS (blk ++ [u])).length + 1 + t := by
    rw [hL, tapeP_length, hIP, regfile_unsel]
  have hdrop : L.drop (1 + ip.length + z)
      = regfileNS (blk ++ [u]) ++ 0 :: 0 :: List.replicate (t - 2) 0 := by
    rw [hL, show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) by rw [hIP]; omega,
      tapeP_drop_file, regfile_unsel, hpad]
  -- cells of the file, addressed from its start
  have hcell : ∀ i, L.getD (1 + ip.length + z + i) default
      = (regfileNS (blk ++ [u]) ++ 0 :: 0 :: List.replicate (t - 2) 0).getD i default := by
    intro i
    rw [← hdrop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  -- stage 1: open, cross the gap, over the separator into the first run
  have h1 := sel_opens ip z (blk ++ [u]) (blk ++ [u]).length (by omega)
  have hconv1 : tapeAt (tapeP ip z (blk ++ [u]) (blk ++ [u]).length t) (1 + ip.length)
      = tapeAt (tape ip z (blk ++ [u]) (blk ++ [u]).length) (1 + ip.length) :=
    tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length]; omega)
  have hconv2 : tapeAt (tape (ip ++ [1]) (z - 1) (blk ++ [u]) (blk ++ [u]).length) (1 + ip.length + z)
      = tapeAt L (1 + ip.length + z) :=
    (tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length, hIP, regfile_unsel]; omega)).symm
  rw [hconv1]
  rw [hconv2] at h1
  have hc0 : L.getD (1 + ip.length + z) default = 0 := by
    rw [show 1 + ip.length + z = 1 + ip.length + z + 0 from rfl, hcell]
    cases blk with
    | nil => exact absurd rfl hblk
    | cons v r => simp [regfileNS]
  have hc1 : L.getD (1 + ip.length + z + 1) default = 1 := by
    rw [hcell]
    cases blk with
    | nil => exact absurd rfl hblk
    | cons v r => simp [regfileNS, regCells, List.replicate_succ]
  have h2 := step_same_right machine selB selB L (1 + ip.length + z) (by rw [hLlen]; omega)
    (by rw [hc0]; exact selB_skip)
  have h3 := step_same_right machine selB selC L (1 + ip.length + z + 1) (by rw [hLlen]; omega)
    (by rw [hc1]; exact selB_enter)
  -- stage 2: scan the whole file to the padding's `00`
  have h4 := sel_scan_block (List.replicate (t - 2) 0) (blk ++ [u]) L (1 + ip.length + z) hne hdrop
    (by rw [hLlen]; omega)
  -- stage 3: the flips, at the first padding cell
  have hcellB : ∀ i, L.getD (1 + ip.length + z + ((regfileNS blk).length + i)) default
      = ((0 : Fin 2) :: (List.replicate (u + 1) 1 ++ 0 :: 0 :: List.replicate (t - 2) 0)).getD i
        default := by
    intro i
    rw [hcell, hNS, List.append_assoc, getD_append_add]
    simp [List.append_assoc]
  have hmark : L.getD (1 + ip.length + z + ((regfileNS blk).length + (u + 2))) default = 0 := by
    rw [hcellB, show u + 2 = u + 1 + 1 + 0 by omega, getD_block_shift]; rfl
  have hrun : ∀ j, 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 1) ≤ j →
      j < 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) → L.getD j default = 1 := by
    intro j hj hj'
    obtain ⟨i, rfl⟩ : ∃ i, j = 1 + ip.length + z + ((regfileNS blk).length + i) :=
      ⟨j - (1 + ip.length + z + (regfileNS blk).length), by omega⟩
    rw [hcellB]
    exact getD_block_one (u + 1) i _ (by omega) (by omega)
  have hsep : L.getD (1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 2)) default
      = 0 := by
    rw [show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 2)
        = 1 + ip.length + z + ((regfileNS blk).length + 0) by omega, hcellB]
    rfl
  have h5 := sel_turn L (1 + ip.length + z + ((regfileNS blk).length + (u + 2))) u
    (by rw [hLlen, hNSlen]; omega) (by omega) hmark hrun hsep
  rw [hNSlen] at h4
  -- the two writes select the last register and eat one blank of padding
  have hset : (L.set (1 + ip.length + z + ((regfileNS blk).length + (u + 2))) 1).set
      (1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 1)) 0
      = tapeP (ip ++ [1]) (z - 1) (blk ++ [u]) blk.length (t - 1) := by
    rw [show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 1)
        = 1 + ip.length + z + ((regfileNS blk).length + 1) by omega]
    have e : ∀ i, 1 + ip.length + z + i = 1 + (ip ++ [1]).length + (z - 1) + i := by
      intro i; rw [hIP]; omega
    have hLR : L = tapeR (ip ++ [1]) (z - 1) (regfileNS (blk ++ [u]) ++ List.replicate t 0) := by
      rw [hL, tapeP, tape_eq_tapeR, regfile_unsel]; simp [tapeR, List.append_assoc]
    rw [hLR, e, tapeR_set, e, tapeR_set, tapeP, tape_eq_tapeR]
    have hpad' : List.replicate t (0 : Fin 2) = [0, 0] ++ List.replicate (t - 2) 0 := by
      rw [hpad]; rfl
    have hpad'' : List.replicate (t - 1) (0 : Fin 2) = [0] ++ List.replicate (t - 2) 0 := by
      rw [show t - 1 = (t - 2) + 1 by omega, List.replicate_succ]; rfl
    rw [hpad', hpad'', ← List.append_assoc, ← List.append_assoc,
      set_append_lt _ _ _ _ (by simp; omega), set_append_lt _ _ _ _ (by simp; omega),
      regfile_sel_first blk u]
    simp [tapeR, List.append_assoc]
  rw [hset] at h5
  -- stage 4: home; the head is inside the file, so the padding is invisible
  have hfile' : regfile (blk ++ [u]) blk.length = regfileNS blk ++ 0 :: (0 :: regCells u) := by
    rw [regfile_split blk u []]; simp [regfileNS]
  have hRlen' : (regfile (blk ++ [u]) blk.length).length = (regfileNS blk).length + (u + 3) := by
    rw [hfile']; simp [regCells]
  have hconv3 : tapeAt (tapeP (ip ++ [1]) (z - 1) (blk ++ [u]) blk.length (t - 1))
        (1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 2))
      = tapeAt (tape (ip ++ [1]) (z - 1) (blk ++ [u]) blk.length)
        (1 + ip.length + z + (regfileNS blk).length) := by
    rw [show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) - (u + 2)
        = 1 + ip.length + z + (regfileNS blk).length by omega]
    exact tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length, hIP, hRlen']; omega)
  rw [hconv3] at h5
  have h6 := walk_home ip z (blk ++ [u]) blk.length blk (0 :: regCells u) hfile' hz
  have hconv4 : tapeAt (tape ip z (blk ++ [u]) blk.length) ip.length
      = tapeAt (tapeP ip z (blk ++ [u]) blk.length (t - 1)) ip.length :=
    (tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length]; omega)).symm
  rw [hconv4] at h6
  exact (((((h1.trans machine h2).trans machine h3).trans machine h4).trans machine h5).trans
    machine h6)

/-! ### `SEL`, end to end -/

/-- **The `SEL` operation of the 156-state Markov machine, proved.**

From `1.sel` with register `blk.length + 1` selected, the machine returns to `6.continue.0`
with the selection moved one register left, every register value unchanged, and the instruction
pointer advanced by `breakIP 0` — the sibling step of the decision DAG. The gap has grown by
the `m` cells the break erased, which is the room `DECNZ` later spends.

The pointer is written `descend X ++ 1^m`: a car-descent followed by `m` cdr-descents, which is
the general shape of a pointer at an instruction. -/
theorem sel_run (X : List (Fin 2)) (m z : ℕ) (blk : List ℕ) (u a : ℕ) (post : List ℕ)
    (hz : 2 ≤ z) :
    ReachesM machine
      (cfg sel (descend X ++ List.replicate m 1) z (blk ++ u :: a :: post) (blk.length + 1))
      ⟨cont0, tapeAt (tape (breakIP 0 (descend X ++ List.replicate m 1)) (z + m)
        (blk ++ u :: a :: post) blk.length) X.length⟩ := by
  set ip : List (Fin 2) := descend X ++ List.replicate m 1 with hip
  have hlen : ip.length = X.length + 1 + m := by simp [hip, descend]; omega
  have hpre : blk ++ [u] ≠ [] := by simp
  have hregs : (blk ++ [u]) ++ a :: post = blk ++ u :: a :: post := by simp
  have hNS : (regfileNS (blk ++ [u])).length = (regfileNS blk).length + (u + 2) := by
    rw [regfileNS_append]
    simp [regfileNS, regCells]
  -- 1–3: mark, cross the gap, scan to the marker
  have h1 := sel_to_marker ip z (blk ++ [u]) a post hpre hz
  rw [hregs, hNS] at h1
  simp only [List.length_append, List.length_singleton] at h1
  -- 4–5: the flips
  have h2 := sel_marker_to_home ip z blk u a post hz
  -- 6–7: home across the file and the gap, mark erased
  have h3 := sel_home ip z blk u a post hz
  -- 8: the pointer surgery
  have h4 := brk_run X m z (blk ++ u :: a :: post) blk.length
  rw [← hip] at h4
  rw [show X.length + 1 + m = ip.length by rw [hlen]] at h4
  exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-- **The `INC` operation of the 156-state Markov machine, proved.**

From `1.inc` with register `pre.length` selected, the machine returns to `6.continue.0` with
that register incremented, every other register unchanged, the selection cleared, and the
pointer advanced by `breakIP 0`. -/
theorem inc_run (X : List (Fin 2)) (m z : ℕ) (pre : List ℕ) (a : ℕ) (post : List ℕ)
    (hpre : pre ≠ []) (hz : 2 ≤ z) :
    ReachesM machine
      (cfg inc (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length)
      ⟨cont0, tapeAt (tape (breakIP 0 (descend X ++ List.replicate m 1)) (z + m)
        (pre ++ (a + 1) :: post) (pre ++ (a + 1) :: post).length) X.length⟩ := by
  set ip : List (Fin 2) := descend X ++ List.replicate m 1 with hip
  have hlen : ip.length = X.length + 1 + m := by simp [hip, descend]; omega
  have h1 := inc_to_home ip z pre a post hpre hz
  have h2 := walk_home ip z (pre ++ (a + 1) :: post) (pre ++ (a + 1) :: post).length pre
    (regCells (a + 1) ++ regfileNS post)
    (by rw [regfile_unsel, regfileNS_append]; simp [regfileNS, List.append_assoc]) hz
  have h3 := brk_run X m z (pre ++ (a + 1) :: post) (pre ++ (a + 1) :: post).length
  rw [← hip] at h3
  rw [show X.length + 1 + m = ip.length by rw [hlen]] at h3
  exact ((h1.trans machine h2).trans machine h3)

/-- **`DECNZ` opens.** Mark the pointer, cross the gap and the file's leading separator, then
blank the first cell of the first register — leaving the head one cell inside its run, which is
exactly where `dec_shift_block` starts. -/
theorem dec_enter (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sl : ℕ) (hz : 2 ≤ z)
    (hne : regs ≠ []) (hsel : 0 < sl)
    (hlen : 1 + ip.length + z + 1 < (tape (ip ++ [1]) (z - 1) regs sl).length) :
    ReachesM machine (cfg dec ip z regs sl)
      ⟨decC, tapeAt ((tape (ip ++ [1]) (z - 1) regs sl).set (1 + ip.length + z + 1) 0)
        (1 + ip.length + z + 2)⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hcell0 : (tape (ip ++ [1]) (z - 1) regs sl).getD (1 + ip.length + z) default = 0 := by
    rw [show 1 + ip.length + z = 1 + (ip ++ [1]).length + (z - 1) + 0 by rw [hIP]; omega,
      tape_file_cell]
    exact regfile_head_zero regs sl hne
  have hcell1 : (tape (ip ++ [1]) (z - 1) regs sl).getD (1 + ip.length + z + 1) default = 1 := by
    rw [show 1 + ip.length + z + 1 = 1 + (ip ++ [1]).length + (z - 1) + 1 by rw [hIP]; omega,
      tape_file_cell]
    exact regfile_second_one regs sl hne hsel
  have h1 := dec_opens ip z regs sl (by omega)
  have h2 := step_same_right machine decB decB (tape (ip ++ [1]) (z - 1) regs sl)
    (1 + ip.length + z) (by omega) (by rw [hcell0]; exact decB_skip)
  have h3 := step_write_right machine decB decC (tape (ip ++ [1]) (z - 1) regs sl)
    (1 + ip.length + z + 1) hlen 0 (by rw [hcell1]; exact decB_erase)
  exact (h1.trans machine h2).trans machine h3

/-! ### `DECNZ`, on this machine

All four mechanisms, instantiated. `REG BLOCK 1` slides right (paying for the pointer's growth),
the selected register is tested and decremented, `REG BLOCK 2` slides left to close up, and the
spurious cell written past the file is erased on the way out. A zero register skips all of that
and leaves by the alternate return.
-/

/-- `REG BLOCK 1` slides one cell right. -/
theorem dec_shift_block (rest : List (Fin 2)) (tl : List ℕ) (v : ℕ) (P : List (Fin 2)) :
    ReachesM machine
      ⟨decC, tapeAt (P ++ (List.replicate v 1 ++ (regfileNS tl ++ 0 :: 0 :: rest))) P.length⟩
      ⟨decE, tapeAt (P ++ (List.replicate v 1 ++ (1 :: (regfileNS tl ++ 0 :: rest))))
        (P.length + v + (regfileNS tl).length + 2)⟩ :=
  shift_block machine decC decD decE decC_run decC_sep decD_more decD_mark rest tl v P

/-- The register is zero: nothing is written and the machine takes the alternate return. -/
theorem dec_is_zero (l : List (Fin 2)) (p : ℕ) (hp : p + 1 < l.length) (hp2 : 2 ≤ p)
    (hrun : l.getD p default = 1) (hsep : l.getD (p + 1) default = 0)
    (hbelow : l.getD (p - 1) default = 0) :
    ReachesM machine ⟨decE, tapeAt l p⟩ ⟨ret2, tapeAt l (p - 2)⟩ :=
  decnz_zero machine decE decF decG ret2 decE_run decE_end decF_back decG_zero l p hp hp2
    hrun hsep hbelow

/-- The register is non-zero: its last cell is erased. -/
theorem dec_is_pos (l : List (Fin 2)) (p a : ℕ) (hp : p + a + 1 < l.length)
    (hrun : ∀ j, p ≤ j → j < p + a + 1 → l.getD j default = 1)
    (hsep : l.getD (p + a + 1) default = 0) (ha : 1 ≤ a) :
    ReachesM machine ⟨decE, tapeAt l p⟩ ⟨decH, tapeAt (l.set (p + a) 0) (p + a + 1)⟩ :=
  decnz_pos machine decE decF decG decH decE_run decE_end decF_back decG_pos decH_erase l p a
    hp hrun hsep ha

/-- `REG BLOCK 2` slides one cell left, closing up behind the decremented register. -/
theorem dec_shift_left (X : List (Fin 2)) (hX : X.getD 0 default = 0) (hXlen : 0 < X.length)
    (post : List ℕ) (P : List (Fin 2)) :
    ReachesM machine ⟨decH, tapeAt (P ++ (regfileNS post ++ X)) P.length⟩
      ⟨decH, tapeAt (P ++ (regfileSL post ++ X)) (P.length + (regfileNS post).length)⟩ :=
  shift_left_block machine decE decF decG decH decI decE_run decE_end decF_back
    decG_pos decH_erase decH_extend decI_more X hX hXlen post P

/-- The tail: the cell written past the file is erased again, and the machine heads home. -/
theorem dec_tail (l : List (Fin 2)) (s : ℕ) (hs : s + 1 < l.length) (hs0 : 0 < s)
    (h0 : l.getD s default = 0) (h1 : l.getD (s + 1) default = 0) :
    ReachesM machine ⟨decH, tapeAt l s⟩ ⟨ret1, tapeAt l (s - 1)⟩ :=
  decnz_tail machine decH decI sel ret1 decH_extend decI_end sel_erase l s hs hs0 h0 h1

/-- **`DECNZ` opens and slides `REG BLOCK 1` right.** Every register keeps its value, the
selection is cleared, and the gap gains one cell — the room the instruction pointer spends on
its next descent. The head is left on the selected register's run, ready for the zero test.

This is `shifted_file` on the machine:
`tape (ip ++ [1]) (z-1) regs sel  ↦  tape (ip ++ [1]) z regs regs.length`. -/
theorem dec_shift (ip : List (Fin 2)) (z : ℕ) (v0 : ℕ) (tl : List ℕ) (a : ℕ) (post : List ℕ)
    (hz : 2 ≤ z) :
    ReachesM machine (cfg dec ip z ((v0 :: tl) ++ a :: post) (v0 :: tl).length)
      ⟨decE, tapeAt (tape (ip ++ [1]) z ((v0 :: tl) ++ a :: post)
          ((v0 :: tl) ++ a :: post).length)
        (1 + ip.length + z + (regfileNS (v0 :: tl)).length + 2)⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hne : (v0 :: tl) ++ a :: post ≠ [] := by simp
  have hsel : 0 < (v0 :: tl).length := by simp
  have hlen : 1 + ip.length + z + 1
      < (tape (ip ++ [1]) (z - 1) ((v0 :: tl) ++ a :: post) (v0 :: tl).length).length := by
    rw [tape_length, hIP, regfile_length _ _ (by simp)]
    simp
    omega
  have h1 := dec_enter ip z ((v0 :: tl) ++ a :: post) (v0 :: tl).length hz hne hsel hlen
  rw [tape_decnz_enter ip z v0 tl a post (by omega)] at h1
  have h2 := dec_shift_block (regCells a ++ regfileNS post) tl v0
    (1 :: (((ip ++ [1]) ++ List.replicate (z - 1) 0) ++ [0, 0]))
  rw [tapeR_split_two_length, hIP] at h2
  rw [tape_decnz_shifted ip z v0 tl a post (by omega)] at h2
  refine ((h1.cast machine ?_).trans machine h2).cast machine ?_
  · congr 2
    omega
  · congr 2
    simp [regfileNS, regCells]
    omega

/-- `dec_shift` for an arbitrary non-empty block of preceding registers. -/
theorem dec_shift' (ip : List (Fin 2)) (z : ℕ) (pre : List ℕ) (hpre : pre ≠ []) (a : ℕ)
    (post : List ℕ) (hz : 2 ≤ z) :
    ReachesM machine (cfg dec ip z (pre ++ a :: post) pre.length)
      ⟨decE, tapeAt (tape (ip ++ [1]) z (pre ++ a :: post) (pre ++ a :: post).length)
        (1 + ip.length + z + (regfileNS pre).length + 2)⟩ := by
  obtain ⟨v0, tl, rfl⟩ : ∃ v0 tl, pre = v0 :: tl := by
    cases pre with
    | nil => exact absurd rfl hpre
    | cons v t => exact ⟨v, t, rfl⟩
  exact dec_shift ip z v0 tl a post hz

/-- **The failing branch, as far as `6.break.1`.** The register was zero, so nothing on the tape
changed beyond the shift: the same registers, no selection, and one more cell of gap. The
machine arrives at `break.1` rather than `break.0`, which is the extra level that turns `decnz`
into a conditional. -/
theorem dec_zero_to_break (ip : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u : ℕ) (post : List ℕ)
    (hpost : post ≠ []) (hz : 2 ≤ z) :
    ReachesM machine
      (cfg dec ip z ((blk ++ [u]) ++ 0 :: post) (blk ++ [u]).length)
      ⟨brk1, tapeAt (tape ip (z + 1) ((blk ++ [u]) ++ 0 :: post)
        ((blk ++ [u]) ++ 0 :: post).length) ip.length⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hL : (regfileNS (blk ++ [u])).length = (regfileNS blk).length + (u + 2) := by
    rw [regfileNS_append]
    simp [regfileNS, regCells]
  have hNS0 : regfileNS (0 :: post) = (0 : Fin 2) :: 1 :: regfileNS post := by
    simp [regfileNS, regCells]
  have hNS0len : (regfileNS (0 :: post)).length = 2 + (regfileNS post).length := by
    rw [hNS0]; simp; omega
  have hp0 : (regfileNS post).getD 0 default = 0 := by
    cases post with
    | nil => exact absurd rfl hpost
    | cons w r => simp [regfileNS]
  have hpostlen : 2 ≤ (regfileNS post).length := by
    cases post with
    | nil => exact absurd rfl hpost
    | cons w r => simp [regfileNS, regCells]; omega
  have hfile : regfile ((blk ++ [u]) ++ 0 :: post) ((blk ++ [u]) ++ 0 :: post).length
      = regfileNS blk ++ ((0 : Fin 2) :: (regCells u ++ regfileNS (0 :: post))) := by
    rw [regfile_unsel, List.append_assoc, regfileNS_append]
    simp [regfileNS, List.append_assoc]
  have hf : ∀ i, (tape (ip ++ [1]) z ((blk ++ [u]) ++ 0 :: post)
        ((blk ++ [u]) ++ 0 :: post).length).getD
        (1 + ip.length + z + 1 + ((regfileNS blk).length + i)) default
      = ((0 : Fin 2) :: (List.replicate (u + 1) 1 ++ regfileNS (0 :: post))).getD i default := by
    intro i
    rw [show 1 + ip.length + z + 1 + ((regfileNS blk).length + i)
        = 1 + (ip ++ [1]).length + z + ((regfileNS blk).length + i) by rw [hIP]; omega,
      tape_file_cell, hfile, getD_append_add]
    simp [regCells, List.append_assoc]
  have hlen : (tape (ip ++ [1]) z ((blk ++ [u]) ++ 0 :: post)
      ((blk ++ [u]) ++ 0 :: post).length).length
      = ip.length + 1 + z + ((regfileNS blk).length + (u + 2) + (regfileNS (0 :: post)).length)
        + 1 := by
    rw [tape_length, hIP, hfile]
    simp [regCells]
    omega
  have hbelow : (tape (ip ++ [1]) z ((blk ++ [u]) ++ 0 :: post)
      ((blk ++ [u]) ++ 0 :: post).length).getD
      (1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 2))) default = 0 := by
    rw [hf (u + 2), show u + 2 = u + 1 + 1 + 0 by omega, getD_block_shift, hNS0]
    rfl
  have hrun0 : (tape (ip ++ [1]) z ((blk ++ [u]) ++ 0 :: post)
      ((blk ++ [u]) ++ 0 :: post).length).getD
      (1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 3))) default = 1 := by
    rw [hf (u + 3), show u + 3 = u + 1 + 1 + 1 by omega, getD_block_shift, hNS0]
    rfl
  have hsep : (tape (ip ++ [1]) z ((blk ++ [u]) ++ 0 :: post)
      ((blk ++ [u]) ++ 0 :: post).length).getD
      (1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 4))) default = 0 := by
    rw [hf (u + 4), show u + 4 = u + 1 + 1 + 2 by omega, getD_block_shift, hNS0]
    simpa using hp0
  -- 1. open and slide REG BLOCK 1 right
  have h1 := dec_shift' ip z (blk ++ [u]) (by simp) 0 post hz
  -- 2. the register is zero
  have h2 := dec_is_zero _ (1 + ip.length + z + (regfileNS (blk ++ [u])).length + 2)
    (by rw [hlen, hL]; omega) (by omega)
    (by rw [hL, show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) + 2
        = 1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 3)) by omega]; exact hrun0)
    (by rw [hL, show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) + 2 + 1
        = 1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 4)) by omega]; exact hsep)
    (by rw [hL, show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) + 2 - 1
        = 1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 2)) by omega]; exact hbelow)
  -- 3. cross the last register's run back to its separator
  have hcross : ∀ j, 1 + ip.length + z + (regfileNS blk).length + 1 < j →
      j ≤ 1 + ip.length + z + (regfileNS (blk ++ [u])).length →
      (tape (ip ++ [1]) z ((blk ++ [u]) ++ 0 :: post)
        ((blk ++ [u]) ++ 0 :: post).length).getD j default = 1 := by
    intro j hj hj'
    obtain ⟨i, rfl⟩ : ∃ i, j = 1 + ip.length + z + 1 + ((regfileNS blk).length + i) :=
      ⟨j - (1 + ip.length + z + 1 + (regfileNS blk).length), by rw [hL] at hj'; omega⟩
    rw [hf i]
    exact getD_block_one (u + 1) i _ (by omega) (by rw [hL] at hj'; omega)
  have h3 := scan_left machine ret2 _ (u + 1)
    (1 + ip.length + z + (regfileNS (blk ++ [u])).length)
    (by rw [hlen, hL]; omega) (by rw [hL]; omega)
    (fun j hj hj' => by rw [hcross j (by rw [hL] at hj; omega) hj']; exact ret2_run)
  -- 4. home, ending one level deeper than a successful operation
  have h4 := walk_home_fail ip (z + 1) ((blk ++ [u]) ++ 0 :: post)
    ((blk ++ [u]) ++ 0 :: post).length blk (regCells u ++ regfileNS (0 :: post))
    (by rw [hfile]) (by omega)
  simp only [Nat.add_sub_cancel] at h4
  refine ((((h1.trans machine h2).cast machine ?_).trans machine h3).cast machine ?_).trans
    machine h4
  · congr 2
  · congr 2
    rw [hL]
    omega

/-- **The failing branch on the last register.** With no register after it, the separator that
`dec_is_zero` reads past the run is the first blank of the padding; otherwise identical to
`dec_zero_to_break`. Stated on the unpadded tape at both ends, since the head stays inside it. -/
theorem dec_zero_to_break_last (ip : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u : ℕ) (hz : 2 ≤ z) :
    ReachesM machine
      (cfg dec ip z ((blk ++ [u]) ++ [0]) (blk ++ [u]).length)
      ⟨brk1, tapeAt (tape ip (z + 1) ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length)
        ip.length⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hL : (regfileNS (blk ++ [u])).length = (regfileNS blk).length + (u + 2) := by
    rw [regfileNS_append]
    simp [regfileNS, regCells]
  have hfile : regfile ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length
      = regfileNS blk ++ ((0 : Fin 2) :: (regCells u ++ [0, 1])) := by
    rw [regfile_unsel, List.append_assoc, regfileNS_append]
    simp [regfileNS, regCells, List.append_assoc]
  set L := tapeP (ip ++ [1]) z ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length 1 with hL'
  have hRlen : (regfile ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length).length
      = (regfileNS blk).length + (u + 4) := by
    rw [hfile]; simp [regCells]
  have hlen : L.length = ip.length + 1 + z + ((regfileNS blk).length + (u + 4)) + 1 + 1 := by
    rw [hL', tapeP_length, hIP, hRlen]
  have hf : ∀ i, i < u + 4 → L.getD (1 + ip.length + z + 1 + ((regfileNS blk).length + i)) default
      = ((0 : Fin 2) :: (List.replicate (u + 1) 1 ++ [0, 1])).getD i default := by
    intro i hi
    rw [hL', show 1 + ip.length + z + 1 + ((regfileNS blk).length + i)
        = 1 + (ip ++ [1]).length + z + ((regfileNS blk).length + i) by rw [hIP]; omega,
      tapeP_file_cell _ _ _ _ _ _ (by rw [hRlen]; omega), hfile, getD_append_add]
    simp [regCells, List.append_assoc]
  have hbelow : L.getD (1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 2))) default = 0 := by
    rw [hf (u + 2) (by omega), show u + 2 = u + 1 + 1 + 0 by omega, getD_block_shift]; rfl
  have hrun0 : L.getD (1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 3))) default = 1 := by
    rw [hf (u + 3) (by omega), show u + 3 = u + 1 + 1 + 1 by omega, getD_block_shift]; rfl
  have hsep : L.getD (1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 4))) default = 0 := by
    have hp := tapeP_pad_cell (ip ++ [1]) z ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length 1 0
      (by omega)
    rw [tape_length, hIP, hRlen] at hp
    rw [← hL'] at hp
    rw [show 1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 4))
        = ip.length + 1 + z + ((regfileNS blk).length + (u + 4)) + 1 + 0 by omega]
    exact hp
  -- 1. open and slide REG BLOCK 1 right
  have h1 := dec_shift' ip z (blk ++ [u]) (by simp) 0 [] hz
  have hconv1 : tapeAt (tape (ip ++ [1]) z ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length)
        (1 + ip.length + z + (regfileNS (blk ++ [u])).length + 2)
      = tapeAt L (1 + ip.length + z + (regfileNS (blk ++ [u])).length + 2) :=
    (tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length, hIP, hRlen, hL]; omega)).symm
  rw [hconv1] at h1
  -- 2. the register is zero
  have h2 := dec_is_zero L (1 + ip.length + z + (regfileNS (blk ++ [u])).length + 2)
    (by rw [hlen, hL]; omega) (by omega)
    (by rw [hL, show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) + 2
        = 1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 3)) by omega]; exact hrun0)
    (by rw [hL, show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) + 2 + 1
        = 1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 4)) by omega]; exact hsep)
    (by rw [hL, show 1 + ip.length + z + ((regfileNS blk).length + (u + 2)) + 2 - 1
        = 1 + ip.length + z + 1 + ((regfileNS blk).length + (u + 2)) by omega]; exact hbelow)
  -- 3. cross the last register's run back to its separator
  have hcross : ∀ j, 1 + ip.length + z + (regfileNS blk).length + 1 < j →
      j ≤ 1 + ip.length + z + (regfileNS (blk ++ [u])).length → L.getD j default = 1 := by
    intro j hj hj'
    obtain ⟨i, rfl⟩ : ∃ i, j = 1 + ip.length + z + 1 + ((regfileNS blk).length + i) :=
      ⟨j - (1 + ip.length + z + 1 + (regfileNS blk).length), by rw [hL] at hj'; omega⟩
    rw [hf i (by rw [hL] at hj'; omega)]
    exact getD_block_one (u + 1) i _ (by omega) (by rw [hL] at hj'; omega)
  have h3 := scan_left machine ret2 L (u + 1)
    (1 + ip.length + z + (regfileNS (blk ++ [u])).length)
    (by rw [hlen, hL]; omega) (by rw [hL]; omega)
    (fun j hj hj' => by rw [hcross j (by rw [hL] at hj; omega) hj']; exact ret2_run)
  -- 4. home, ending one level deeper than a successful operation
  have hconv2 : tapeAt L (1 + ip.length + z + (regfileNS (blk ++ [u])).length - (u + 1))
      = tapeAt (tape (ip ++ [1]) z ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length)
        (1 + ip.length + (z + 1) + (regfileNS blk).length) := by
    rw [show 1 + ip.length + z + (regfileNS (blk ++ [u])).length - (u + 1)
        = 1 + ip.length + (z + 1) + (regfileNS blk).length by rw [hL]; omega, hL']
    exact tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length, hIP, hRlen]; omega)
  rw [hconv2] at h3
  have h4 := walk_home_fail ip (z + 1) ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length blk
    (regCells u ++ [0, 1]) (by rw [hfile]) (by omega)
  simp only [Nat.add_sub_cancel] at h4
  refine (((h1.trans machine h2).cast machine ?_).trans machine h3).trans machine h4
  congr 2

/-- `break.1` on this machine. -/
theorem brk1_run (X : List (Fin 2)) (m1 m2 z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM machine
      ⟨brk1, tapeAt (tape (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1)
        z regs sel) (X.length + 1 + m1 + 1 + m2)⟩
      ⟨cont0, tapeAt (tape (X ++ [1]) (z + m2 + 1 + m1) regs sel) X.length⟩ :=
  break1_run machine brk1 brk0 cont0 brk1_erase brk1_down brk0_erase brk0_flip X m1 m2 z regs sel

/-- **The failing branch of `DECNZ`, end to end.** The register was zero: no value changed, the
selection is cleared, the gap grew by the shift's cell plus the cells the break erased, and
execution resumes one level further out than a successful operation would. -/
theorem decnz_zero_run (X : List (Fin 2)) (m1 m2 z : ℕ) (blk : List ℕ) (u : ℕ) (post : List ℕ)
    (hpost : post ≠ []) (hz : 2 ≤ z) :
    ReachesM machine
      (cfg dec (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z
        ((blk ++ [u]) ++ 0 :: post) (blk ++ [u]).length)
      ⟨cont0, tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ 0 :: post)
        ((blk ++ [u]) ++ 0 :: post).length) X.length⟩ := by
  have h1 := dec_zero_to_break
    (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z blk u post hpost hz
  have h2 := brk1_run X m1 m2 (z + 1) ((blk ++ [u]) ++ 0 :: post)
    ((blk ++ [u]) ++ 0 :: post).length
  have hlen : (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1).length
      = X.length + 1 + m1 + 1 + m2 := by
    simp [descend]
    omega
  rw [hlen] at h1
  exact h1.trans machine h2

/-- `decnz_zero_run` for the last register. -/
theorem decnz_zero_run_last (X : List (Fin 2)) (m1 m2 z : ℕ) (blk : List ℕ) (u : ℕ) (hz : 2 ≤ z) :
    ReachesM machine
      (cfg dec (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z
        ((blk ++ [u]) ++ [0]) (blk ++ [u]).length)
      ⟨cont0, tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ [0])
        ((blk ++ [u]) ++ [0]).length) X.length⟩ := by
  have h1 := dec_zero_to_break_last
    (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z blk u hz
  have h2 := brk1_run X m1 m2 (z + 1) ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length
  have hlen : (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1).length
      = X.length + 1 + m1 + 1 + m2 := by
    simp [descend]
    omega
  rw [hlen] at h1
  exact h1.trans machine h2

/-- `dec_shift'` transported to the padded tape: both heads sit well inside the register file,
so the padding is invisible. -/
theorem dec_shiftP (ip : List (Fin 2)) (z : ℕ) (pre : List ℕ) (hpre : pre ≠ []) (a : ℕ)
    (post : List ℕ) (t : ℕ) (hz : 2 ≤ z) :
    ReachesM machine
      ⟨dec, tapeAt (tapeP ip z (pre ++ a :: post) pre.length t) (1 + ip.length)⟩
      ⟨decE, tapeAt (tapeP (ip ++ [1]) z (pre ++ a :: post) (pre ++ a :: post).length t)
        (1 + ip.length + z + (regfileNS pre).length + 2)⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hpreL : (regfileNS pre).length + (a + 2) ≤ (regfileNS (pre ++ a :: post)).length := by
    rw [regfileNS_append]
    simp [regfileNS, regCells]
  rw [tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length]; omega),
    tapeAt_tapeP _ _ _ _ _ _ (by
      rw [tape_length, hIP, regfile_unsel]
      omega)]
  exact dec_shift' ip z pre hpre a post hz

/-- **The decrement, on the padded tape.** After the shift the machine is on the selected
register's run; with the register non-zero its last cell is erased, leaving the head on the
separator that follows — the head of `REG BLOCK 2`. -/
theorem dec_decrement (ip : List (Fin 2)) (z : ℕ) (pre : List ℕ) (hpre : pre ≠ []) (a : ℕ)
    (ha : 1 ≤ a) (post : List ℕ) (t : ℕ) (ht : 2 ≤ t) (hz : 2 ≤ z) :
    ReachesM machine
      ⟨decE, tapeAt (tapeP (ip ++ [1]) z (pre ++ a :: post) (pre ++ a :: post).length t)
        (1 + ip.length + z + (regfileNS pre).length + 2)⟩
      ⟨decH, tapeAt ((tapeP (ip ++ [1]) z (pre ++ a :: post) (pre ++ a :: post).length t).set
          (1 + ip.length + z + (regfileNS pre).length + 2 + a) 0)
        (1 + ip.length + z + (regfileNS pre).length + 2 + a + 1)⟩ := by
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hfile : regfile (pre ++ a :: post) (pre ++ a :: post).length
      = regfileNS pre ++ ((0 : Fin 2) :: (List.replicate (a + 1) 1 ++ regfileNS post)) := by
    rw [regfile_unsel, regfileNS_append]
    simp [regfileNS, regCells, List.append_assoc]
  have hRlen : (regfile (pre ++ a :: post) (pre ++ a :: post).length).length
      = (regfileNS pre).length + (a + 2) + (regfileNS post).length := by
    rw [hfile]; simp; omega
  have hf : ∀ i, i < (a + 2) + (regfileNS post).length →
      (tapeP (ip ++ [1]) z (pre ++ a :: post) (pre ++ a :: post).length t).getD
        (1 + ip.length + z + 1 + ((regfileNS pre).length + i)) default
      = ((0 : Fin 2) :: (List.replicate (a + 1) 1 ++ regfileNS post)).getD i default := by
    intro i hi
    rw [show 1 + ip.length + z + 1 + ((regfileNS pre).length + i)
        = 1 + (ip ++ [1]).length + z + ((regfileNS pre).length + i) by rw [hIP]; omega,
      tapeP_file_cell _ _ _ _ _ _ (by rw [hRlen]; omega), hfile, getD_append_add]
  have hrun : ∀ j, 1 + ip.length + z + (regfileNS pre).length + 2 ≤ j →
      j < 1 + ip.length + z + (regfileNS pre).length + 2 + a + 1 →
      (tapeP (ip ++ [1]) z (pre ++ a :: post) (pre ++ a :: post).length t).getD j default = 1 := by
    intro j hj hj'
    obtain ⟨i, rfl⟩ : ∃ i, j = 1 + ip.length + z + 1 + ((regfileNS pre).length + i) :=
      ⟨j - (1 + ip.length + z + 1 + (regfileNS pre).length), by omega⟩
    rw [hf i (by omega)]
    exact getD_block_one (a + 1) i _ (by omega) (by omega)
  have hsep : (tapeP (ip ++ [1]) z (pre ++ a :: post) (pre ++ a :: post).length t).getD
      (1 + ip.length + z + (regfileNS pre).length + 2 + a + 1) default = 0 := by
    cases post with
    | nil =>
      -- the last register: the separator after its run is the first cell of the padding
      have hp := tapeP_pad_cell (ip ++ [1]) z (pre ++ [a]) (pre ++ [a]).length t 0 (by omega)
      rw [tape_length, hIP, hRlen] at hp
      simp only [regfileNS, List.length_nil, Nat.add_zero] at hp
      rw [show 1 + ip.length + z + (regfileNS pre).length + 2 + a + 1
          = ip.length + 1 + z + ((regfileNS pre).length + (a + 2)) + 1 + 0 by omega]
      exact hp
    | cons w r =>
      rw [show 1 + ip.length + z + (regfileNS pre).length + 2 + a + 1
          = 1 + ip.length + z + 1 + ((regfileNS pre).length + (a + 1 + 1 + 0)) by omega,
        hf _ (by simp [regfileNS, regCells]), getD_block_shift]
      simp [regfileNS]
  exact dec_is_pos _ (1 + ip.length + z + (regfileNS pre).length + 2) a
    (by rw [tapeP_length, hIP, hRlen]; omega) hrun hsep ha

/-- The walk home from the end of the file, on this machine — what a successful `DECNZ` uses. -/
theorem walk_home_end (ip : List (Fin 2)) (z : ℕ) (regs : List ℕ) (t : ℕ) (ht : 1 ≤ t)
    (hne : regs ≠ []) (hz : 2 ≤ z) :
    ReachesM machine
      ⟨ret1, tapeAt (tapeP (ip ++ [1]) (z - 1) regs regs.length t)
        (1 + ip.length + z + (regfileNS regs).length)⟩
      ⟨brk0, tapeAt (tapeP ip z regs regs.length t) ip.length⟩ :=
  walk_home_all machine ret1 ret1a ret1b brk0 ret1_run ret1_sep ret1a_more ret1a_gap
    ret1b_gap ret1b_mark ip z regs t ht hne hz

/-- **The successful branch of `DECNZ`, end to end.** The selected register is decremented,
every other register keeps its value, the selection is cleared, and the gap has grown by the
shift's cell plus the cells the break erased. Execution resumes at the sibling of the current
node — `break.0`, exactly as `SEL` and `INC` do. -/
theorem decnz_pos_run (X : List (Fin 2)) (m z : ℕ) (pre : List ℕ) (hpre : pre ≠ []) (a : ℕ)
    (ha : 1 ≤ a) (post : List ℕ) (t : ℕ) (ht : 2 ≤ t) (hz : 2 ≤ z) :
    ReachesM machine
      ⟨dec, tapeAt (tapeP (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length t)
        (1 + (descend X ++ List.replicate m 1).length)⟩
      ⟨cont0, tapeAt (tape (X ++ [1]) (z + 1 + m) (pre ++ (a - 1) :: post)
        (pre ++ (a - 1) :: post).length) X.length⟩ := by
  set ip : List (Fin 2) := descend X ++ List.replicate m 1 with hip
  set Pfx : List (Fin 2) := 1 :: (((ip ++ [1]) ++ List.replicate z 0)
    ++ (regfileNS pre ++ ((0 : Fin 2) :: (List.replicate a 1 ++ [0])))) with hPfx
  have hiplen : ip.length = X.length + 1 + m := by
    rw [hip, descend]
    simp
    omega
  have hIP : (ip ++ [1]).length = ip.length + 1 := by simp
  have hNS' : (regfileNS (pre ++ (a - 1) :: post)).length
      = (regfileNS pre).length + (a + 1) + (regfileNS post).length := by
    rw [regfileNS_append]
    simp [regfileNS, regCells]
    omega
  have hPlen : Pfx.length = 1 + ip.length + z + (regfileNS pre).length + 2 + a + 1 := by
    rw [hPfx]
    simp [hIP]
    omega
  have hzero : (List.replicate t (0 : Fin 2)).getD 0 default = 0 := by
    cases t with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  -- 1–2: open, slide REG BLOCK 1 right, decrement
  have h1 := dec_shiftP ip z pre hpre a post t hz
  have h2 := dec_decrement ip z pre hpre a ha post t ht hz
  have hsplit := tapeP_decnz_split (ip ++ [1]) z pre a post t
  rw [hIP, show 1 + (ip.length + 1) + z + ((regfileNS pre).length + (a + 1))
      = 1 + ip.length + z + (regfileNS pre).length + 2 + a by omega, ← hPfx] at hsplit
  rw [hsplit] at h2
  -- 3: REG BLOCK 2 slides left
  have h3 := dec_shift_left (List.replicate t 0) hzero (by simp; omega) post Pfx
  rw [hPlen] at h3
  -- 4: the tail erases the cell written past the file
  have hpad : ∀ j, j < t → (Pfx ++ (regfileSL post ++ List.replicate t 0)).getD
      (Pfx.length + (regfileNS post).length + j) default = 0 := by
    intro j hj
    rw [show Pfx.length + (regfileNS post).length + j
        = Pfx.length + ((regfileNS post).length + j) by omega, getD_append_add,
      show (regfileNS post).length = (regfileSL post).length from (regfileSL_length post).symm,
      getD_append_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]
    rfl
  have h4 := dec_tail (Pfx ++ (regfileSL post ++ List.replicate t 0))
    (Pfx.length + (regfileNS post).length)
    (by simp [regfileSL_length]; omega) (by rw [hPlen]; omega)
    (by simpa using hpad 0 (by omega)) (by
      rw [show Pfx.length + (regfileNS post).length + 1
          = Pfx.length + (regfileNS post).length + 1 from rfl]
      exact hpad 1 (by omega))
  -- 5: the file is now the decremented one, with one more blank
  rw [hPlen] at h4
  have h34 := h3.trans machine h4
  rw [hPfx, tapeP_decnz_done (ip ++ [1]) z pre a post t ha] at h34
  -- 6: home from the end of the file, then the pointer surgery
  have h5 := walk_home_end ip (z + 1) (pre ++ (a - 1) :: post) (t + 1) (by omega) (by simp)
    (by omega)
  simp only [Nat.add_sub_cancel] at h5
  have hconv : tapeAt (tapeP ip (z + 1) (pre ++ (a - 1) :: post)
      (pre ++ (a - 1) :: post).length (t + 1)) ip.length
      = tapeAt (tape ip (z + 1) (pre ++ (a - 1) :: post)
        (pre ++ (a - 1) :: post).length) ip.length :=
    tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length]; omega)
  rw [hconv, hNS', show 1 + ip.length + (z + 1)
      + ((regfileNS pre).length + (a + 1) + (regfileNS post).length)
      = 1 + ip.length + z + (regfileNS pre).length + 2 + a + 1 + (regfileNS post).length - 1 by
    omega] at h5
  have h6 := brk_run X m (z + 1) (pre ++ (a - 1) :: post) (pre ++ (a - 1) :: post).length
  rw [breakIP_ones, ← hip, ← hiplen] at h6
  exact (((h1.trans machine h2).trans machine h34).trans machine h5).trans machine h6

/-- **Dispatch, end to end, on this machine.** From `6.continue.0` at the far end of the
instruction pointer — where every register operation leaves the head — the machine walks back to
the marker, off into the blank tape, turns round, and enters the decision DAG on the pointer's
first cell. The tape is untouched throughout.

`hsafe` is the one hypothesis about the compiled program: the pointer holds no five consecutive
car-descents. -/
theorem dispatch_full_run (l : List (Fin 2)) (b i : ℕ) (hb : 5 ≤ b)
    (hlen : b + i < (List.replicate b (0 : Fin 2) ++ l).length)
    (hmark : l.getD 0 default = 1) (hl0 : 0 < l.length)
    (hsafe : ∀ s', s' ≤ i → dcount (List.replicate b (0 : Fin 2) ++ l) 0 (b + i) s' < 5) :
    ReachesM machine ⟨cont0, tapeAt (List.replicate b 0 ++ l) (b + i)⟩
      ⟨dag0, tapeAt (List.replicate b 0 ++ l) (b + 1)⟩ :=
  dispatch_full machine cont0 disp1 disp2 disp3 disp4 root dag0 cont0_run cont0_gap disp1_gap
    disp2_gap disp3_gap disp4_turn root_gap root_mark disp1_more disp2_more disp3_more disp4_more
    l b i hb hlen hmark hl0 hsafe

/-- **The dispatcher's walk on this machine.** From `6.continue.0` anywhere on the instruction
pointer, the machine walks left one cell per step, resetting its counter on every cdr-descent,
as long as the pointer contains no five consecutive car-descents. -/
theorem dispatch_walk_run (l : List (Fin 2)) (s i k : ℕ) (hil : i < l.length) (hk : k < 5)
    (hsi : s ≤ i) (hsafe : ∀ s', s' ≤ s → dcount l k i s' < 5) :
    ReachesM machine ⟨dstate cont0 disp1 disp2 disp3 disp4 k, tapeAt l i⟩
      ⟨dstate cont0 disp1 disp2 disp3 disp4 (dcount l k i s), tapeAt l (i - s)⟩ :=
  dispatch_walk machine cont0 disp1 disp2 disp3 disp4 cont0_run cont0_gap disp1_gap disp2_gap
    disp3_gap disp1_more disp2_more disp3_more disp4_more l s i k hil hk hsi hsafe

/-! ### The boot

From the blank tape the machine builds its working layout: a left-hand marker, a 51-cell gap,
and **202 registers**, all zero except one holding 1 — the `z = 1` the program starts from. It
takes 41 871 steps, far too many to prove by hand, and `Turing.Tape` is a quotient so the run
cannot be evaluated directly. `lrun` runs it on the list representation instead, checking as it
goes that the head stays inside the list, and `lrun_sound` lifts the result.
-/

/-- The register file the boot lays down: 202 registers, all zero but for `z = 1`. -/
def regs0 : List ℕ := List.replicate 132 0 ++ [1] ++ List.replicate 69 0

/-- The boot, run on the list representation. The list is padded so the head — which reaches
20 cells to the left of where it starts — never leaves it. -/
theorem boot_list :
    lrun machine 41871 (some (⟨0, by decide⟩, List.replicate 520 0, 30))
      = some (dag0, List.replicate 10 0 ++ tape [] 51 regs0 regs0.length ++ List.replicate 53 0,
          11) := by
  native_decide

set_option maxRecDepth 4000 in
/-- **The boot.** From the blank tape the machine reaches the root of the decision DAG with an
empty instruction pointer, a 51-cell gap and 202 registers, one of which holds 1. -/
theorem boot :
    steps machine 41871 (some (init (by decide : 0 < n)))
      = some ⟨dag0, tapeAt (tape [] 51 regs0 regs0.length) 1⟩ := by
  have hinit : init (n := n) (k := k) (by decide)
      = ⟨⟨0, by decide⟩, tapeAt (List.replicate 520 (0 : Fin 2)) 30⟩ := by
    unfold init
    exact congrArg _ (tapeAt_blank (k := 2) 520 30 (by omega)).symm
  rw [hinit]
  have h := lrun_sound machine 41871 ⟨0, by decide⟩ (List.replicate 520 0) 30 dag0
    (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length ++ List.replicate 53 0) 11 boot_list
  have htape : tapeAt (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length
        ++ List.replicate 53 0) 11
      = tapeAt (tape [] 51 regs0 regs0.length) 1 := by
    show tapeAt (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length
        ++ List.replicate 53 (default : Fin 2)) 11 = _
    rw [tapeAt_append_blanks (List.replicate 10 0 ++ tape [] 51 regs0 regs0.length) 11 53
        (by rw [List.length_append, tape_length]; simp; omega),
      show (11 : ℕ) = 10 + 1 from rfl]
    exact tapeAt_blanks_append (tape [] 51 regs0 regs0.length) 1 10
  rw [h, htape]

/-! ### The instruction cycle, as the machine actually performs it

Measured on the running machine, one cycle from `main().0` back to `5.root` is

```
cycle 1:  DAG walk → 3.z → 1.inc   → 2.ret1 → break → continue → dispatch → root
cycle 2:  DAG walk → 3.c → 1.sel   → …
cycle 3:  DAG walk → 3.c → 3.d → 1.sel → …
cycle 4:  DAG walk → 3.c → 3.d → 3.d0 → 1.sel → …
```

**One framework operation per cycle**, so `sel_run`, `inc_run` and `decnz_*_run` are each a whole
cycle's work and `dispatch_full_run` closes it.

The growing `3.r` chain looked at first like a walk over the register file locating the selection
marker. It is not. Recording the cells it reads shows it reading positions just past the
pointer — `3.c@-15` reads 0, then next cycle reads 1 there and 0 at −14, then 1, 1, 0 — that is
the *instruction pointer's own trailing run*, which `break.0` lengthens by one every cycle. The
`3.r` states are ordinary decision-DAG nodes for the chain `sel, sel, …, sel, op` that the
compiler emits to reach register `r`, and the walk over them is the ordinary DAG descent.

Confirmed against the table: **all 20 `3.r` states are transparent** — they write the bit back
and step right, exactly as `Transparent` requires. So `dag_walk_run` already covers the selector
chain, and no separate lemma is needed. Of the 93 DAG states, 71 are transparent in both
branches; the other 22 are the nodes whose branch is an instruction, a break or `halt`, which is
where a cycle leaves the walk.
-/

/-! ### The exit structure of the decision DAG

Read off the generated table. The descent walks 113 nodes — the 93 decision-DAG states and the
20 register-selector states, which are ordinary transparent nodes. Their branches are:

| branch | leads to | count |
|---|---|---|
| car (reading 0, a fresh descent) | another node | 93 |
| car | `1.sel` | 20 |
| cdr (reading 1, after a `break.0`) | another node | 88 |
| cdr | `1.inc` | 1 |
| cdr | `1.decnz` | 1 |
| cdr | `halt` | 1 |
| cdr | `break.1` / `break.4` | 4 |
| cdr | `continue.0` / `continue.1` | 18 |

So a cycle leaves the walk in one of **45 places**: 22 register operations, 22 pointer surgeries,
and the single `halt`. That `1.inc` and `1.decnz` each appear once is the compiler's
common-subsequence sharing at work; the 20 `1.sel` exits are the per-register selector chains.

This is the finite object that has to be matched against the Markov register program, and it is
small enough to enumerate.
-/

/-! ### One instruction cycle

Everything above composes into the machine's fetch–execute cycle: from the root of the decision
DAG, walk the instruction pointer, take the car branch into a register operation, perform it,
and dispatch back to the root with the pointer advanced. The pointer is the program counter;
`breakIP` is how it advances.
-/

/-- **One `SEL` cycle.** From `main().0` with pointer `X`, the machine walks `X` through the DAG
to a node whose car branch is `1.sel`, performs the selection, and returns to `main().0` with
pointer `X ++ [1]`, the selection one register to the left, and the gap one cell shorter — the
cell the pointer now occupies. -/
theorem cycle_sel (X : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u a : ℕ) (post : List ℕ)
    (q : Fin n) (b : ℕ) (hb : 5 ≤ b) (hz : 3 ≤ z)
    (hpath : DagPath machine dag0 X) (hwalk : dagWalk machine dag0 X = some q)
    (hq : machine q 0 = some (sel, ⟨Dir.right, 0⟩))
    (hsafe : ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length) 0 (b + X.length) s' < 5) :
    ReachesM machine
      ⟨dag0, tapeAt (tape X z (blk ++ u :: a :: post) (blk.length + 1)) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length) 1⟩ := by
  -- 1. walk the pointer through the DAG
  have h1 := dag_walk_run machine X dag0 q (tape X z (blk ++ u :: a :: post) (blk.length + 1)) 1
    (by rw [tape_length]; omega)
    (fun j hj => tape_ptr_cell X z (blk ++ u :: a :: post) (blk.length + 1) j hj) hpath hwalk
  -- 2. the car branch: descend into `1.sel`
  have h2 := enter_instruction machine q sel X z (blk ++ u :: a :: post) (blk.length + 1)
    (by omega) hq
  -- 3. the selection itself
  have h3 := sel_run X 0 (z - 1) blk u a post (by omega)
  rw [breakIP_ones, Nat.add_zero, List.replicate_zero, List.append_nil] at h3
  -- 4. dispatch back to the root
  have hconv : tapeAt (tape (X ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length) X.length
      = tapeAt (List.replicate b (0 : Fin 2)
          ++ tape (X ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length) (b + X.length) :=
    (tapeAt_blanks_append _ X.length b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length) (b + 1)
      = tapeAt (tape (X ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length) 1 :=
    tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z - 1) (blk ++ u :: a :: post) blk.length)
    b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega) hsafe
  rw [← hconv, hconv'] at h4
  exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-- **One `SEL` cycle from nothing selected.** Selects the last register. -/
theorem cycle_sel_first (X : List (Fin 2)) (z : ℕ) (blk : List ℕ) (u : ℕ) (hblk : blk ≠ [])
    (q : Fin n) (b : ℕ) (hb : 5 ≤ b) (hz : 3 ≤ z)
    (hpath : DagPath machine dag0 X) (hwalk : dagWalk machine dag0 X = some q)
    (hq : machine q 0 = some (sel, ⟨Dir.right, 0⟩)) (hsafe : IPSafe X) :
    ReachesM machine
      ⟨dag0, tapeAt (tape X z (blk ++ [u]) (blk ++ [u]).length) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z - 1) (blk ++ [u]) blk.length) 1⟩ := by
  have h1 := dag_walk_run machine X dag0 q (tape X z (blk ++ [u]) (blk ++ [u]).length) 1
    (by rw [tape_length]; omega) (fun j hj => tape_ptr_cell X z _ _ j hj) hpath hwalk
  have h2 := enter_instruction machine q sel X z (blk ++ [u]) (blk ++ [u]).length (by omega) hq
  -- the selection, on the padded tape
  have hpad : tapeAt (tape (descend X) (z - 1) (blk ++ [u]) (blk ++ [u]).length)
        (1 + (descend X).length)
      = tapeAt (tapeP (descend X) (z - 1) (blk ++ [u]) (blk ++ [u]).length 2)
        (1 + (descend X).length) :=
    (tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length]; omega)).symm
  rw [hpad] at h2
  have h3 := sel_first (descend X) (z - 1) blk u hblk (by omega) 2 (le_refl _)
  have hconv3 : tapeAt (tapeP (descend X) (z - 1) (blk ++ [u]) blk.length (2 - 1)) (descend X).length
      = tapeAt (tape (descend X) (z - 1) (blk ++ [u]) blk.length) (descend X).length :=
    tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length]; omega)
  rw [hconv3] at h3
  -- the break, then dispatch
  have h4 := brk_run X 0 (z - 1) (blk ++ [u]) blk.length
  rw [breakIP_ones, Nat.add_zero, List.replicate_zero, List.append_nil] at h4
  have hdl : (descend X).length = X.length + 1 := by simp [descend]
  rw [hdl] at h3 h2
  have hconv : tapeAt (tape (X ++ [1]) (z - 1) (blk ++ [u]) blk.length) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z - 1) (blk ++ [u]) blk.length)
        (b + X.length) := (tapeAt_blanks_append _ X.length b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z - 1) (blk ++ [u]) blk.length) (b + 1)
      = tapeAt (tape (X ++ [1]) (z - 1) (blk ++ [u]) blk.length) 1 := tapeAt_blanks_append _ 1 b
  have h5 := dispatch_full_run (tape (X ++ [1]) (z - 1) (blk ++ [u]) blk.length) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega)
    (hsafe_cycle X (z - 1) _ _ b hsafe)
  rw [← hconv, hconv'] at h5
  exact (((h1.trans machine h2).trans machine h3).trans machine h4).trans machine h5

/-- **One `INC` cycle.** `INC` is entered on the *cdr* branch — the node reads the pointer's
last cell, a `1`, and steps into `1.inc` — so the DAG walk ends in the instruction state itself
and there is no descent. The pointer is `X ++ [0] ++ 1^m`; afterwards it is `X ++ [1]`, the `m`
trailing cells having been returned to the gap. -/
theorem cycle_inc (X : List (Fin 2)) (m z : ℕ) (pre : List ℕ) (hpre : pre ≠ []) (a : ℕ)
    (post : List ℕ) (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z)
    (hpath : DagPath machine dag0 (descend X ++ List.replicate m 1))
    (hwalk : dagWalk machine dag0 (descend X ++ List.replicate m 1) = some inc)
    (hsafe : ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z + m) (pre ++ (a + 1) :: post) (pre ++ (a + 1) :: post).length)
        0 (b + X.length) s' < 5) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z + m) (pre ++ (a + 1) :: post)
        (pre ++ (a + 1) :: post).length) 1⟩ := by
  have h1 := dag_walk_run machine (descend X ++ List.replicate m 1) dag0 inc
    (tape (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length) 1
    (by rw [tape_length]; omega)
    (fun j hj => tape_ptr_cell _ z (pre ++ a :: post) pre.length j hj) hpath hwalk
  have h3 := inc_run X m z pre a post hpre hz
  rw [breakIP_ones] at h3
  have hconv : tapeAt (tape (X ++ [1]) (z + m) (pre ++ (a + 1) :: post)
        (pre ++ (a + 1) :: post).length) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + m) (pre ++ (a + 1) :: post)
          (pre ++ (a + 1) :: post).length) (b + X.length) :=
    (tapeAt_blanks_append _ X.length b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + m)
        (pre ++ (a + 1) :: post) (pre ++ (a + 1) :: post).length) (b + 1)
      = tapeAt (tape (X ++ [1]) (z + m) (pre ++ (a + 1) :: post)
          (pre ++ (a + 1) :: post).length) 1 :=
    tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z + m) (pre ++ (a + 1) :: post)
      (pre ++ (a + 1) :: post).length) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega) hsafe
  rw [← hconv, hconv'] at h4
  exact (h1.trans machine h3).trans machine h4

/-- **One successful `DECNZ` cycle.** Entered on the cdr like `INC`. The register is decremented
and the pointer becomes `X ++ [1]` — the same successor `INC` and `SEL` produce. -/
theorem cycle_decnz_pos (X : List (Fin 2)) (m z : ℕ) (pre : List ℕ) (hpre : pre ≠ []) (a : ℕ)
    (ha : 1 ≤ a) (post : List ℕ) (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z)
    (hpath : DagPath machine dag0 (descend X ++ List.replicate m 1))
    (hwalk : dagWalk machine dag0 (descend X ++ List.replicate m 1) = some dec)
    (hsafe : ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z + 1 + m) (pre ++ (a - 1) :: post) (pre ++ (a - 1) :: post).length)
        0 (b + X.length) s' < 5) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z + 1 + m) (pre ++ (a - 1) :: post)
        (pre ++ (a - 1) :: post).length) 1⟩ := by
  have h1 := dag_walk_run machine (descend X ++ List.replicate m 1) dag0 dec
    (tape (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length) 1
    (by rw [tape_length]; omega)
    (fun j hj => tape_ptr_cell _ z (pre ++ a :: post) pre.length j hj) hpath hwalk
  -- the decrement writes past the file, so it runs on the padded tape
  have hpad : tapeAt (tape (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length)
        (1 + (descend X ++ List.replicate m 1).length)
      = tapeAt (tapeP (descend X ++ List.replicate m 1) z (pre ++ a :: post) pre.length 2)
        (1 + (descend X ++ List.replicate m 1).length) :=
    (tapeAt_tapeP _ _ _ _ _ _ (by rw [tape_length]; omega)).symm
  rw [hpad] at h1
  have h3 := decnz_pos_run X m z pre hpre a ha post 2 (by omega) hz
  have hconv : tapeAt (tape (X ++ [1]) (z + 1 + m) (pre ++ (a - 1) :: post)
        (pre ++ (a - 1) :: post).length) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + 1 + m)
          (pre ++ (a - 1) :: post) (pre ++ (a - 1) :: post).length) (b + X.length) :=
    (tapeAt_blanks_append _ X.length b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + 1 + m)
        (pre ++ (a - 1) :: post) (pre ++ (a - 1) :: post).length) (b + 1)
      = tapeAt (tape (X ++ [1]) (z + 1 + m) (pre ++ (a - 1) :: post)
          (pre ++ (a - 1) :: post).length) 1 :=
    tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z + 1 + m) (pre ++ (a - 1) :: post)
      (pre ++ (a - 1) :: post).length) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega) hsafe
  rw [← hconv, hconv'] at h4
  exact (h1.trans machine h3).trans machine h4

/-- **One failing `DECNZ` cycle — the conditional.** The register was zero, so nothing changes
but the pointer, and the pointer becomes `breakIP 1`, not `breakIP 0`: with the pointer
`X ++ [0] ++ 1^m1 ++ [0] ++ 1^m2` the successor is `X ++ [1]`, one level *further out* than the
`X ++ [0] ++ 1^m1 ++ [1]` a success would give. That is how a failing `decnz` reaches a
different program point. -/
theorem cycle_decnz_zero (X : List (Fin 2)) (m1 m2 z : ℕ) (blk : List ℕ) (u : ℕ)
    (post : List ℕ) (hpost : post ≠ []) (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z)
    (hpath : DagPath machine dag0
      (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1))
    (hwalk : dagWalk machine dag0
      (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = some dec)
    (hsafe : ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ 0 :: post)
          ((blk ++ [u]) ++ 0 :: post).length) 0 (b + X.length) s' < 5) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z
        ((blk ++ [u]) ++ 0 :: post) (blk ++ [u]).length) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ 0 :: post)
        ((blk ++ [u]) ++ 0 :: post).length) 1⟩ := by
  have h1 := dag_walk_run machine
    (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) dag0 dec
    (tape (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z
      ((blk ++ [u]) ++ 0 :: post) (blk ++ [u]).length) 1
    (by rw [tape_length]; omega)
    (fun j hj => tape_ptr_cell _ z ((blk ++ [u]) ++ 0 :: post) (blk ++ [u]).length j hj)
    hpath hwalk
  have h3 := decnz_zero_run X m1 m2 z blk u post hpost hz
  have hconv : tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ 0 :: post)
        ((blk ++ [u]) ++ 0 :: post).length) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1)
          ((blk ++ [u]) ++ 0 :: post) ((blk ++ [u]) ++ 0 :: post).length) (b + X.length) :=
    (tapeAt_blanks_append _ X.length b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1)
        ((blk ++ [u]) ++ 0 :: post) ((blk ++ [u]) ++ 0 :: post).length) (b + 1)
      = tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ 0 :: post)
          ((blk ++ [u]) ++ 0 :: post).length) 1 :=
    tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ 0 :: post)
      ((blk ++ [u]) ++ 0 :: post).length) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega) hsafe
  rw [← hconv, hconv'] at h4
  exact (h1.trans machine h3).trans machine h4

/-! ### The first instruction, with every hypothesis discharged by evaluation

The cycle theorems ask for `DagPath`, `dagWalk … = some q`, the entry row, and `hsafe`. Each is
a fact about the fixed table and a fixed pointer, so each is decided by `native_decide`, and the
cycle becomes a theorem with no hypothesis about the program at all.

After the boot the pointer is empty: `main().0` reads a blank, takes its car into `3.z.inc`, which
reads a blank and takes its car into `1.sel`. In the cycle theorems' terms that is `cycle_sel`
with `X = [0]` — the walk crosses `main().0` and ends at `3.z.inc`, whose car is `1.sel`.
-/

/-- `3.z.inc`, the node the boot's first descent reaches. -/
def zinc : Fin n := ⟨50, by decide⟩

theorem first_walk : dagWalk machine dag0 [0] = some zinc := by native_decide
theorem first_path : dagPathB machine dag0 [0] = true := by native_decide
theorem first_entry : machine zinc 0 = some (sel, ⟨Dir.right, 0⟩) := by native_decide
theorem first_safe : IPSafe [0] := by decide

/-- **The program's first instruction is a `SEL`**, and this is what it does to the tape: from
the boot's layout with pointer `[0]`, the selection moves one register left, the pointer becomes
`[0, 1]`, and the gap loses a cell. No hypothesis remains — every side condition was decided. -/
theorem first_instruction (z : ℕ) (hz : 3 ≤ z) (blk : List ℕ) (u a : ℕ) (post : List ℕ) :
    ReachesM machine
      ⟨dag0, tapeAt (tape [0] z (blk ++ u :: a :: post) (blk.length + 1)) 1⟩
      ⟨dag0, tapeAt (tape [0, 1] (z - 1) (blk ++ u :: a :: post) blk.length) 1⟩ :=
  cycle_sel [0] z blk u a post zinc 5 (le_refl _) hz (dagPath_of_B machine _ _ first_path)
    first_walk first_entry (hsafe_cycle [0] (z - 1) _ _ 5 first_safe)

/-! ### The program's pointers, measured

Running the machine for 2.2 million steps and recording, at every `main().0`, the pointer the
descent consumes (`entry pointer`), the instruction entered and the pointer at the next
`main().0`:

* **480 distinct (entry pointer, instruction) pairs**, deterministic — the same entry pointer
  always runs the same instruction. The pointer *is* the program counter.
* Split: 392 `SEL`, 33 `INC`, 30 `DECNZ`-success, 25 `DECNZ`-zero. The `SEL`s dominate because
  every register reference costs one `SEL` per register of distance.
* **The longest run of blanks inside any homeward pointer is 4** — exactly `IPSafe`'s bound
  `< 5` and exactly the dispatch depth the compiler chose. `hsafe` is never violated, and the
  compiler's `max_zeros` is tight.
* The gap at `main().0` is never below **37**; the framework's `2 ≤ z` has thirty cells to spare.
* Max entry pointer length **39**.
* In **2123 of 2225** consecutive pairs the next pointer is `breakIP 0` (or `breakIP 1` for a
  failing `decnz`) of the entry pointer — the four `cycle_*` theorems exactly. The other 102 are
  `INC` cycles after which the next walk meets a `continue.1` or `break.4` node *before* any
  instruction: a loop back-edge or a multi-level exit, which performs pointer surgery and returns
  to `main().0` without running an instruction. That is a fifth kind of cycle, made of
  `break_ones` steps and `dispatch_full_run`, and is what `cycle_continue` below covers.

Nothing here is assumed by any theorem; it is what fixes the finite table the refinement will
walk, and it says `IPSafe` will decide to `true` on every pointer in it.
-/

/-- `continue.1` on this machine. -/
theorem cont1_run (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) :
    ReachesM machine
      ⟨cont1, tapeAt (tape (X ++ [1]) (z + 1) regs sel) (X.length + 1)⟩
      ⟨cont0, tapeAt (tape X (z + 2) regs sel) X.length⟩ :=
  continue1_run machine cont1 cont0 cont1_erase cont1_skip X z regs sel

/-- `cycle_decnz_zero` for the last register. The register was zero, so nothing changes
but the pointer, and the pointer becomes `breakIP 1`, not `breakIP 0`: with the pointer
`X ++ [0] ++ 1^m1 ++ [0] ++ 1^m2` the successor is `X ++ [1]`, one level *further out* than the
`X ++ [0] ++ 1^m1 ++ [1]` a success would give. That is how a failing `decnz` reaches a
different program point. -/
theorem cycle_decnz_zero_last (X : List (Fin 2)) (m1 m2 z : ℕ) (blk : List ℕ) (u : ℕ)
    (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z)
    (hpath : DagPath machine dag0
      (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1))
    (hwalk : dagWalk machine dag0
      (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) = some dec)
    (hsafe : ∀ s', s' ≤ X.length →
      dcount (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ [0])
          ((blk ++ [u]) ++ [0]).length) 0 (b + X.length) s' < 5) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z
        ((blk ++ [u]) ++ [0]) (blk ++ [u]).length) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ [0])
        ((blk ++ [u]) ++ [0]).length) 1⟩ := by
  have h1 := dag_walk_run machine
    (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) dag0 dec
    (tape (descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1) z
      ((blk ++ [u]) ++ [0]) (blk ++ [u]).length) 1
    (by rw [tape_length]; omega)
    (fun j hj => tape_ptr_cell _ z ((blk ++ [u]) ++ [0]) (blk ++ [u]).length j hj)
    hpath hwalk
  have h3 := decnz_zero_run_last X m1 m2 z blk u hz
  have hconv : tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ [0])
        ((blk ++ [u]) ++ [0]).length) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1)
          ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length) (b + X.length) :=
    (tapeAt_blanks_append _ X.length b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1)
        ((blk ++ [u]) ++ [0]) ((blk ++ [u]) ++ [0]).length) (b + 1)
      = tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ [0])
          ((blk ++ [u]) ++ [0]).length) 1 :=
    tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) ((blk ++ [u]) ++ [0])
      ((blk ++ [u]) ++ [0]).length) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega) hsafe
  rw [← hconv, hconv'] at h4
  exact (h1.trans machine h3).trans machine h4

/-- **One back-edge cycle — a loop repeating.** The walk along `X ++ [1]` reaches a node whose
cdr branch is `continue.1`; that branch erases the pointer's last `1` and steps left, and
`continue.1` erases the next. No instruction runs. The machine dispatches from `X`, whose own
trailing cells are the loop head's car-descent, so the next walk re-enters the body. Registers
untouched, gap +2. Measured at step 60 230: `1010011 ↦ 10100`. -/
theorem cycle_continue (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (q : Fin n)
    (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z) (hX : 0 < X.length)
    (hpath : DagPath machine dag0 (X ++ [1]))
    (hwalk : dagWalk machine dag0 (X ++ [1]) = some q)
    (hq : machine q 1 = some (cont1, ⟨Dir.left, 0⟩))
    (hsafe : IPSafe X) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (X ++ [1, 1]) z regs sel) 1⟩
      ⟨dag0, tapeAt (tape X (z + 2) regs sel) 1⟩ := by
  have hpre : X ++ [1, 1] = (X ++ [1]) ++ [1] := by simp
  have hlen : (X ++ [1]).length = X.length + 1 := by simp
  have hcells : ∀ j, j < (X ++ [1]).length →
      (tape (X ++ [1, 1]) z regs sel).getD (1 + j) default = (X ++ [1]).getD j default := by
    intro j hj
    rw [hpre, tape_ptr_cell _ z regs sel j (by simp; rw [hlen] at hj; omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
  have h1 := dag_walk_run machine (X ++ [1]) dag0 q (tape (X ++ [1, 1]) z regs sel) 1
    (by rw [tape_length, hlen]; simp; omega) hcells hpath hwalk
  rw [hlen] at h1
  have hcell : (tape (X ++ [1, 1]) z regs sel).getD (1 + (X.length + 1)) default = 1 := by
    rw [hpre]
    have := tape_last_cell (X ++ [1]) 1 z regs sel
    rw [hlen] at this
    simpa [Nat.add_comm] using this
  have hlt : 1 + (X.length + 1) < (tape (X ++ [1, 1]) z regs sel).length := by
    simp [tape_length]; omega
  have h2 := step_write_left machine q cont1 _ (1 + (X.length + 1)) hlt (by omega) 0
    (by rw [hcell]; exact hq)
  have hset : (tape (X ++ [1, 1]) z regs sel).set (1 + (X.length + 1)) 0
      = tape (X ++ [1]) (z + 1) regs sel := by
    rw [hpre]
    have := tape_set_last (X ++ [1]) 1 0 z regs sel
    rw [hlen] at this
    rw [show 1 + (X.length + 1) = X.length + 1 + 1 by omega, this,
      show (X ++ [1]) ++ [(0 : Fin 2)] = (X ++ [1]) ++ [0] from rfl, tape_trailing_zero]
  rw [hset, show 1 + (X.length + 1) - 1 = X.length + 1 by omega] at h2
  have h3 := cont1_run X z regs sel
  have hconv : tapeAt (tape X (z + 2) regs sel) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape X (z + 2) regs sel) (b + X.length) :=
    (tapeAt_blanks_append _ _ b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2) ++ tape X (z + 2) regs sel) (b + 1)
      = tapeAt (tape X (z + 2) regs sel) 1 := tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape X (z + 2) regs sel) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega)
    (hsafe_of_IPSafe X (z + 2) regs sel b hsafe)
  rw [← hconv, hconv'] at h4
  exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-- `while_decnz().n_000.0`, the node whose cdr is the back-edge of the innermost loop. -/
def loopEnd : Fin n := ⟨107, by decide⟩

theorem loop_walk : dagWalk machine dag0 ([1, 0, 1, 0, 0] ++ [1]) = some loopEnd := by
  native_decide
theorem loop_path : dagPathB machine dag0 ([1, 0, 1, 0, 0] ++ [1]) = true := by native_decide
theorem loop_exit : machine loopEnd 1 = some (cont1, ⟨Dir.left, 0⟩) := by native_decide
theorem loop_safe : IPSafe [1, 0, 1, 0, 0] := by decide

/-- **A loop repeats.** The back-edge the machine takes at step 60 230, with every side condition
decided: from pointer `1010011` the machine returns to `main().0` with pointer `10100`, no
register touched. -/
theorem loop_backedge (z : ℕ) (hz : 2 ≤ z) (regs : List ℕ) (sel : ℕ) :
    ReachesM machine
      ⟨dag0, tapeAt (tape ([1, 0, 1, 0, 0] ++ [1, 1]) z regs sel) 1⟩
      ⟨dag0, tapeAt (tape [1, 0, 1, 0, 0] (z + 2) regs sel) 1⟩ :=
  cycle_continue [1, 0, 1, 0, 0] z regs sel loopEnd 5 (le_refl _) hz (by simp)
    (dagPath_of_B machine _ _ loop_path) loop_walk loop_exit loop_safe

/-- **`break.4`, the five-level exit.** Used at four points of the program (`node_018.1`'s cdr):
erase five levels of the pointer and flip the car-bit above them. -/
theorem brk4_run (ms : List ℕ) (hms : ms.length = 5) (X : List (Fin 2)) (z : ℕ) (regs : List ℕ)
    (sel : ℕ) :
    ReachesM machine
      ⟨brk4, tapeAt (tape (levels X ms) z regs sel) (levels X ms).length⟩
      ⟨cont0, tapeAt (tape (X ++ [1]) (z + ms.length + ms.sum - 1) regs sel) X.length⟩ :=
  breakk_run machine 4 tower ms hms X z regs sel

/-- **One multi-level exit cycle.** The walk along `levels X ms ++ [1]` reaches a node whose cdr
branch is `break.4`; that branch erases the pointer's last `1` and steps left, `break.4` erases
five levels, flips the car-bit above them, and the machine dispatches from `X ++ [1]`. No
instruction runs; the registers are untouched. -/
theorem cycle_break4 (X : List (Fin 2)) (ms : List ℕ) (hms : ms.length = 5) (z : ℕ)
    (regs : List ℕ) (sel : ℕ) (q : Fin n) (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z)
    (hpath : DagPath machine dag0 (levels X ms))
    (hwalk : dagWalk machine dag0 (levels X ms) = some q)
    (hq : machine q 1 = some (brk4, ⟨Dir.left, 0⟩))
    (hsafe : IPSafe X) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (levels X ms ++ [1]) z regs sel) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) 1⟩ := by
  set L := levels X ms with hL
  have hLlen : L.length = X.length + ms.length + ms.sum := by rw [hL, levels_length]
  have hcells : ∀ j, j < L.length →
      (tape (L ++ [1]) z regs sel).getD (1 + j) default = L.getD j default := by
    intro j hj
    rw [tape_ptr_cell _ z regs sel j (by simp; omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
  have h1 := dag_walk_run machine L dag0 q (tape (L ++ [1]) z regs sel) 1
    (by rw [tape_length]; simp; omega) hcells hpath hwalk
  -- the exit node's cdr erases the last `1`
  have hcell : (tape (L ++ [1]) z regs sel).getD (1 + L.length) default = 1 := by
    have := tape_last_cell L 1 z regs sel
    simpa [Nat.add_comm] using this
  have hlt : 1 + L.length < (tape (L ++ [1]) z regs sel).length := by
    rw [tape_length]; simp; omega
  have h2 := step_write_left machine q brk4 _ (1 + L.length) hlt (by omega) 0
    (by rw [hcell]; exact hq)
  have hset : (tape (L ++ [1]) z regs sel).set (1 + L.length) 0 = tape L (z + 1) regs sel := by
    have := tape_set_last L 1 0 z regs sel
    rw [show 1 + L.length = L.length + 1 by omega, this,
      show L ++ [(0 : Fin 2)] = L ++ [0] from rfl, tape_trailing_zero]
  rw [hset, show 1 + L.length - 1 = L.length by omega] at h2
  -- five levels erased
  have h3 := brk4_run ms hms X (z + 1) regs sel
  rw [← hL] at h3
  -- dispatch from `X ++ [1]`
  have hconv : tapeAt (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) X.length
      = tapeAt (List.replicate b (0 : Fin 2)
          ++ tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) (b + X.length) :=
    (tapeAt_blanks_append _ _ b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) (b + 1)
      = tapeAt (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) 1 :=
    tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) b
    X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega)
    (hsafe_cycle X _ regs sel b hsafe)
  rw [← hconv, hconv'] at h4
  exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-- **One multi-level exit cycle at level `j`.** `break.j` erases `j + 1` levels of the pointer and flips the bit above them; this is the generic form of `cycle_break4`. The walk along `levels X ms ++ [1]` reaches a node whose cdr
branch is `break.4`; that branch erases the pointer's last `1` and steps left, `break.4` erases
five levels, flips the car-bit above them, and the machine dispatches from `X ++ [1]`. No
instruction runs; the registers are untouched. -/
theorem cycle_breakK (j : ℕ) (hj : j ≤ 4) (X : List (Fin 2)) (ms : List ℕ) (hms : ms.length = j + 1) (z : ℕ)
    (regs : List ℕ) (sel : ℕ) (q : Fin n) (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z)
    (hpath : DagPath machine dag0 (levels X ms))
    (hwalk : dagWalk machine dag0 (levels X ms) = some q)
    (hq : machine q 1 = some (brkSt j, ⟨Dir.left, 0⟩))
    (hsafe : IPSafe X) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (levels X ms ++ [1]) z regs sel) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) 1⟩ := by
  set L := levels X ms with hL
  have hLlen : L.length = X.length + ms.length + ms.sum := by rw [hL, levels_length]
  have hcells : ∀ j, j < L.length →
      (tape (L ++ [1]) z regs sel).getD (1 + j) default = L.getD j default := by
    intro j hj
    rw [tape_ptr_cell _ z regs sel j (by simp; omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
  have h1 := dag_walk_run machine L dag0 q (tape (L ++ [1]) z regs sel) 1
    (by rw [tape_length]; simp; omega) hcells hpath hwalk
  -- the exit node's cdr erases the last `1`
  have hcell : (tape (L ++ [1]) z regs sel).getD (1 + L.length) default = 1 := by
    have := tape_last_cell L 1 z regs sel
    simpa [Nat.add_comm] using this
  have hlt : 1 + L.length < (tape (L ++ [1]) z regs sel).length := by
    rw [tape_length]; simp; omega
  have h2 := step_write_left machine q (brkSt j) _ (1 + L.length) hlt (by omega) 0
    (by rw [hcell]; exact hq)
  have hset : (tape (L ++ [1]) z regs sel).set (1 + L.length) 0 = tape L (z + 1) regs sel := by
    have := tape_set_last L 1 0 z regs sel
    rw [show 1 + L.length = L.length + 1 by omega, this,
      show L ++ [(0 : Fin 2)] = L ++ [0] from rfl, tape_trailing_zero]
  rw [hset, show 1 + L.length - 1 = L.length by omega] at h2
  -- five levels erased
  have h3 := breakk_run machine j { st := brkSt, qc := cont0, erase := fun i hi => brk_erase_all i (by omega), drop := fun i hi => brk_drop_all i (by omega), flip := brk0_flip } ms hms X (z + 1) regs sel
  rw [← hL] at h3
  -- dispatch from `X ++ [1]`
  have hconv : tapeAt (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) X.length
      = tapeAt (List.replicate b (0 : Fin 2)
          ++ tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) (b + X.length) :=
    (tapeAt_blanks_append _ _ b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) (b + 1)
      = tapeAt (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) 1 :=
    tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z + 1 + ms.length + ms.sum - 1) regs sel) b
    X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega)
    (hsafe_cycle X _ regs sel b hsafe)
  rw [← hconv, hconv'] at h4
  exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-- `node_018.1`, whose cdr is the program's five-level exit. -/
def exit4 : Fin n := ⟨104, by decide⟩

theorem exit4_walk : dagWalk machine dag0 (levels [1] [12, 4, 1, 0, 1]) = some exit4 := by
  native_decide
theorem exit4_path : dagPathB machine dag0 (levels [1] [12, 4, 1, 0, 1]) = true := by
  native_decide
theorem exit4_row : machine exit4 1 = some (brk4, ⟨Dir.left, 0⟩) := by native_decide
theorem exit4_safe : IPSafe [1] := by decide

/-- **The five-level exit the machine takes at step 753 244**, every side condition decided:
pointer `1011111111111101111010011 ↦ 11`, registers untouched, gap +24. -/
theorem exit4_cycle (z : ℕ) (hz : 2 ≤ z) (regs : List ℕ) (sel : ℕ) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (levels [1] [12, 4, 1, 0, 1] ++ [1]) z regs sel) 1⟩
      ⟨dag0, tapeAt (tape [1, 1] (z + 1 + 5 + 18 - 1) regs sel) 1⟩ :=
  cycle_break4 [1] [12, 4, 1, 0, 1] rfl z regs sel exit4 5 (le_refl _) hz
    (dagPath_of_B machine _ _ exit4_path) exit4_walk exit4_row exit4_safe

/-- **A cdr straight into `continue.0`.** Seven nodes of the program have this: the node's cdr
erases the pointer's last `1` and hands over to the walk home. Pointer `X ++ [1] ↦ X`, where the
trailing car-descents of `X` (if any) are kept. No instruction runs. -/
theorem cycle_continue0 (X : List (Fin 2)) (z : ℕ) (regs : List ℕ) (sel : ℕ) (q : Fin n)
    (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z) (hX : 0 < X.length)
    (hpath : DagPath machine dag0 X) (hwalk : dagWalk machine dag0 X = some q)
    (hq : machine q 1 = some (cont0, ⟨Dir.left, 0⟩)) (hsafe : IPSafe X) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (X ++ [1]) z regs sel) 1⟩
      ⟨dag0, tapeAt (tape X (z + 1) regs sel) 1⟩ := by
  have hcells : ∀ j, j < X.length →
      (tape (X ++ [1]) z regs sel).getD (1 + j) default = X.getD j default := by
    intro j hj
    rw [tape_ptr_cell _ z regs sel j (by simp; omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
  have h1 := dag_walk_run machine X dag0 q (tape (X ++ [1]) z regs sel) 1
    (by rw [tape_length]; simp; omega) hcells hpath hwalk
  have hcell : (tape (X ++ [1]) z regs sel).getD (1 + X.length) default = 1 := by
    have := tape_last_cell X 1 z regs sel
    simpa [Nat.add_comm] using this
  have hlt : 1 + X.length < (tape (X ++ [1]) z regs sel).length := by
    rw [tape_length]; simp; omega
  have h2 := step_write_left machine q cont0 _ (1 + X.length) hlt (by omega) 0
    (by rw [hcell]; exact hq)
  have hset : (tape (X ++ [1]) z regs sel).set (1 + X.length) 0 = tape X (z + 1) regs sel := by
    have := tape_set_last X 1 0 z regs sel
    rw [show 1 + X.length = X.length + 1 by omega, this,
      show X ++ [(0 : Fin 2)] = X ++ [0] from rfl, tape_trailing_zero]
  rw [hset, show 1 + X.length - 1 = X.length by omega] at h2
  have hconv : tapeAt (tape X (z + 1) regs sel) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape X (z + 1) regs sel) (b + X.length) :=
    (tapeAt_blanks_append _ _ b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2) ++ tape X (z + 1) regs sel) (b + 1)
      = tapeAt (tape X (z + 1) regs sel) 1 := tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape X (z + 1) regs sel) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega)
    (hsafe_of_IPSafe X (z + 1) regs sel b hsafe)
  rw [← hconv, hconv'] at h4
  exact (h1.trans machine h2).trans machine h4

/-- **A cdr straight into `break.1`.** Two nodes of the program have this: the node's cdr erases
the pointer's last `1`, and `break.1` erases two levels and flips the bit above them:
`levels X [m₁, m₂] ++ [1] ↦ X ++ [1]`. -/
theorem cycle_break1 (X : List (Fin 2)) (m1 m2 z : ℕ) (regs : List ℕ) (sel : ℕ) (q : Fin n)
    (b : ℕ) (hb : 5 ≤ b) (hz : 2 ≤ z)
    (hpath : DagPath machine dag0 (levels X [m1, m2]))
    (hwalk : dagWalk machine dag0 (levels X [m1, m2]) = some q)
    (hq : machine q 1 = some (brk1, ⟨Dir.left, 0⟩)) (hsafe : IPSafe X) :
    ReachesM machine
      ⟨dag0, tapeAt (tape (levels X [m1, m2] ++ [1]) z regs sel) 1⟩
      ⟨dag0, tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) regs sel) 1⟩ := by
  set L := levels X [m1, m2] with hL
  have hLeq : L = descend (descend X ++ List.replicate m1 1) ++ List.replicate m2 1 := by
    rw [hL]; simp [levels]
  have hLlen : L.length = X.length + 2 + (m1 + m2) := by rw [hL, levels_length]; simp
  have hcells : ∀ j, j < L.length →
      (tape (L ++ [1]) z regs sel).getD (1 + j) default = L.getD j default := by
    intro j hj
    rw [tape_ptr_cell _ z regs sel j (by simp; omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
  have h1 := dag_walk_run machine L dag0 q (tape (L ++ [1]) z regs sel) 1
    (by rw [tape_length]; simp; omega) hcells hpath hwalk
  have hcell : (tape (L ++ [1]) z regs sel).getD (1 + L.length) default = 1 := by
    have := tape_last_cell L 1 z regs sel
    simpa [Nat.add_comm] using this
  have hlt : 1 + L.length < (tape (L ++ [1]) z regs sel).length := by
    rw [tape_length]; simp; omega
  have h2 := step_write_left machine q brk1 _ (1 + L.length) hlt (by omega) 0
    (by rw [hcell]; exact hq)
  have hset : (tape (L ++ [1]) z regs sel).set (1 + L.length) 0 = tape L (z + 1) regs sel := by
    have := tape_set_last L 1 0 z regs sel
    rw [show 1 + L.length = L.length + 1 by omega, this,
      show L ++ [(0 : Fin 2)] = L ++ [0] from rfl, tape_trailing_zero]
  rw [hset, show 1 + L.length - 1 = L.length by omega] at h2
  have h3 := brk1_run X m1 m2 (z + 1) regs sel
  rw [← hLeq, show X.length + 1 + m1 + 1 + m2 = L.length by omega] at h3
  have hconv : tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) regs sel) X.length
      = tapeAt (List.replicate b (0 : Fin 2) ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1) regs sel)
        (b + X.length) := (tapeAt_blanks_append _ _ b).symm
  have hconv' : tapeAt (List.replicate b (0 : Fin 2)
        ++ tape (X ++ [1]) (z + 1 + m2 + 1 + m1) regs sel) (b + 1)
      = tapeAt (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) regs sel) 1 := tapeAt_blanks_append _ 1 b
  have h4 := dispatch_full_run (tape (X ++ [1]) (z + 1 + m2 + 1 + m1) regs sel) b X.length hb
    (by rw [List.length_append, List.length_replicate, tape_length]; simp; omega)
    (tape_marker _ _ _ _) (by rw [tape_length]; omega)
    (hsafe_cycle X _ regs sel b hsafe)
  rw [← hconv, hconv'] at h4
  exact ((h1.trans machine h2).trans machine h3).trans machine h4

/-! ### What `DECNZ` still needs

The opening and the right shift are chained above. What remains:

* **success** — `dec_shift` → `dec_is_pos` → `dec_shift_left` (`regfile_decnz_flip`) →
  `dec_tail` → `walk_home` → `brk_run`;
* **failure** — `dec_shift` → `dec_is_zero` → a short `scan_left` in `2.ret2` across the
  previous register's run, which is where the head is left → `walk_home_fail` → `break.1`.

That `scan_left` is the one correction found while planning: `dec_is_zero` stops on the last
cell of the previous run, not on a separator, so `walk_home_fail` does not apply directly.
-/

end BBLadder.Markov.F156
