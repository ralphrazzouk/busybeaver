"""Generate lean/BBLadder/<Problem>/Regs<N>.lean: the program's registers as a record, the
embedding into the boot's register file, and the access/update lemmas. See tools/bbcfg.py."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from bbcfg import C, NREG, REGS, RECORD, NS, FNS, SUFFIX, LEAN_DIR, FIRST

# the file, first-declared register rightmost
rev = list(reversed(REGS))            # index FIRST + i  holds  rev[i]
dead = FIRST                          # 192 (Markov, 10 regs) / 194 (Brocard, 8 regs)
assert NREG == 202 and dead > 132, "boot layout assumption: 202 registers with a 1 at 132"

lines = [f"import {NS}.Abstract{SUFFIX}", "", "/-!",
         f"# The {len(REGS)} registers of the {C['problem']} program, as a record -- GENERATED", "",
         f"`tools/gen_regs.py`. Field order is declaration order in the TMBuilder program; in the register",
         f"file the first-declared register is rightmost (index {NREG-1}) and the last is at index {FIRST}.",
         "-/", "", f"namespace {FNS}", "", "open Multi Multi.Framework", "",
         f"structure {RECORD} where"]
for r in REGS:
    lines.append(f"  {r} : ℕ")
lines += ["  deriving Repr, DecidableEq", "",
          f"/-- The dead prefix of the register file: {dead} registers, all `0` but index 132. -/",
          f"def deadPrefix : List ℕ := List.replicate 132 0 ++ 1 :: List.replicate {dead - 133} 0", "",
          f"@[simp] theorem deadPrefix_length : deadPrefix.length = {dead} := by",
          "  rw [deadPrefix, List.length_append, List.length_replicate, List.length_cons,",
          "    List.length_replicate]", "",
          "/-- The register file, first-declared register rightmost. -/",
          f"def {RECORD}.toList (r : {RECORD}) : List ℕ :=",
          "  deadPrefix ++ [" + ", ".join(f"r.{x}" for x in rev) + "]", "",
          f"@[simp] theorem {RECORD}.toList_length (r : {RECORD}) : r.toList.length = {NREG} := by",
          f"  rw [{RECORD}.toList, List.length_append, deadPrefix_length]; rfl", "",
          "/-- \"Nothing selected\" is the file's length. -/", f"def NREG : ℕ := {NREG}", "",
          "section Access", f"variable (r : {RECORD}) (φ : ℕ → ℕ)", "",
          "/-- Reading past the dead prefix. -/",
          "theorem toList_getD (j : ℕ) :",
          f"    r.toList.getD ({dead} + j) 0 = [{', '.join(f'r.{x}' for x in rev)}].getD j 0 := by",
          f"  have h := getD_append_add deadPrefix [{', '.join(f'r.{x}' for x in rev)}] j",
          "  rw [deadPrefix_length] at h", "  exact h", "",
          "/-- Writing past the dead prefix. -/",
          "theorem toList_set (j : ℕ) (v : ℕ) :",
          f"    r.toList.set ({dead} + j) v",
          f"      = deadPrefix ++ [{', '.join(f'r.{x}' for x in rev)}].set j v := by",
          f"  have h := set_append_add deadPrefix [{', '.join(f'r.{x}' for x in rev)}] j v",
          "  rw [deadPrefix_length] at h", "  exact h", ""]
for j, name in enumerate(rev):
    lines += [f"theorem getD_{name} : r.toList.getD {dead+j} 0 = r.{name} := by",
              f"  rw [show ({dead+j}:ℕ) = {dead} + {j} from rfl, toList_getD]; rfl",
              f"theorem upd_{name} : upd r.toList {dead+j} φ = {RECORD}.toList {{r with {name} := φ r.{name}}} := by",
              f"  rw [upd, getD_{name}, show ({dead+j}:ℕ) = {dead} + {j} from rfl, toList_set]; rfl"]
lines += ["", "end Access", "", f"end {FNS}", ""]
open(f"{LEAN_DIR}/Regs{SUFFIX}.lean", "w", encoding="utf-8").write("\n".join(lines))
print(f"wrote {LEAN_DIR}/Regs{SUFFIX}.lean")
