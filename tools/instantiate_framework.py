"""Instantiate the framework proofs for another TMBuilder-compiled machine.

`Framework156.lean` proves every framework mechanism on the Markov machine; the proofs refer to
the machine only through named states (`def sel : Fin n := ⟨19, _⟩`) and `native_decide` row
facts. Another compiled machine has the same rows under the same state names, at different
indices and with a different dispatch depth. This script re-emits the file for a new machine:

  * state indices re-derived by name from the two Machine*.lean files;
  * the depth-4 dispatch tower replaced by `DTower` of the machine's depth, and `IPSafe` by
    `IPSafeD d`;
  * the Markov-specific tail (boot constants, first_instruction, loop/exit instances) dropped.

usage: python tools/instantiate_framework.py <Problem> <M-name> <depth>
   e.g. python tools/instantiate_framework.py Brocard M114 6
"""
import re, sys

problem, mname, depth = sys.argv[1], sys.argv[2], int(sys.argv[3])
src = open("lean/BBLadder/Markov/Framework156.lean", encoding="utf-8").read()
m156 = open("lean/BBLadder/Markov/Machine156.lean", encoding="utf-8").read()
mnew = open(f"lean/BBLadder/{problem}/Machine{mname[1:]}.lean", encoding="utf-8").read()
names156 = re.search(r'\("(.*?)"\.splitOn', m156, re.S).group(1).split()
namesnew = re.search(r'\("(.*?)"\.splitOn', mnew, re.S).group(1).split()
idxnew = {nm: i for i, nm in enumerate(namesnew)}

# ---- cut the Markov-specific tail: everything from the boot section on, except the cycle theorems
# We keep: header .. dispatch_walk_run (before "### The boot"), then the cycle_* theorems and the
# lemmas they need (cont1_run, brk4_run, cycle_break4, cycle_continue0, cycle_break1,
# cycle_decnz_zero_last, cycle_continue).
def block(start_pat, end_pat, text):
    a = text.index(start_pat)
    b = text.index(end_pat, a)
    return text[a:b]

head = src[: src.index("/-! ### The boot")]
cycles = block("/-! ### One instruction cycle", "/-! ### The first instruction", src)
cont1 = block("/-- `continue.1` on this machine. -/", "/-- `while_decnz().n_000.0`", src)
zero_last = block("/-- `cycle_decnz_zero` for the last register.", "/-- **One back-edge cycle", src)
backedge = block("/-- **One back-edge cycle", "/-- `while_decnz().n_000.0`", src)
brk4 = block("/-- **`break.4`, the five-level exit.**", "/-- `node_018.1`, whose cdr", src)
tail = src[src.index("/-- **A cdr straight into `continue.0`.**"):]

out = head + cycles + cont1 + brk4 + tail

# ---- rename namespace / imports
out = out.replace("import BBLadder.Markov.Machine156", f"import BBLadder.{problem}.Machine{mname[1:]}")
out = out.replace("namespace BBLadder.Markov.F156", f"namespace BBLadder.{problem}.F{mname[1:]}")
out = out.replace("end BBLadder.Markov.F156", f"end BBLadder.{problem}.F{mname[1:]}")
out = out.replace("open Multi Multi.Framework M156 Turing", f"open Multi Multi.Framework {mname} Turing")
out = re.sub(r"\bM156\.", f"{mname}.", out)

# ---- re-index every `def name : Fin n := ⟨idx, by decide⟩` by state name
def reindex(m):
    old = int(m.group(2))
    nm = names156[old]
    if nm not in idxnew:
        raise SystemExit(f"state {nm} (Markov index {old}) missing in {mname}")
    return f"def {m.group(1)} : Fin n := ⟨{idxnew[nm]}, by decide⟩"
out = re.sub(r"def (\w+) : Fin n := ⟨(\d+), by decide⟩", reindex, out)

# ---- dispatch tower: replace the four fixed states + facts with a DTower of the right depth
disp_defs = block("/-- `4.dispatch.1` … `.4`, which count the blanks", "/-- `main().0`, the root of the decision DAG. -/", out)
disp_new = "/-- `4.dispatch.1` … `.%d`. -/\n" % depth
for i in range(1, depth + 1):
    disp_new += f"def disp{i} : Fin n := ⟨{idxnew[f'4.dispatch.{i}']}, by decide⟩\n"
out = out.replace(disp_defs, disp_new)

facts_old = block("theorem cont0_gap : machine cont0 0", "theorem root_gap", out)
facts_new = f"theorem cont0_gap : machine cont0 0 = some (disp1, ⟨Dir.left, 0⟩) := by native_decide\n"
for i in range(1, depth):
    facts_new += f"theorem disp{i}_gap : machine disp{i} 0 = some (disp{i+1}, ⟨Dir.left, 0⟩) := by native_decide\n"
facts_new += f"theorem disp{depth}_turn : machine disp{depth} 0 = some (root, ⟨Dir.right, 0⟩) := by native_decide\n"
out = out.replace(facts_old, facts_new)

more_old = block("theorem disp1_more", "theorem ret2_run", out)
more_new = ""
for i in range(1, depth + 1):
    more_new += f"theorem disp{i}_more : machine disp{i} 1 = some (cont0, ⟨Dir.left, 1⟩) := by native_decide\n"
more_new += "\n"
out = out.replace(more_old, more_new)

# the dispatch section: replace dispatch_full_run / dispatch_walk_run by the DTower versions
disp_thms = block("/-- **Dispatch, end to end, on this machine.**", "/-! ### One instruction cycle", out)
st_cases = " | ".join([f"0 => cont0"] + [f"{i} => disp{i}" for i in range(1, depth)] + [f"_ => disp{depth}"])
one_cases = "\n".join([f"    | {i} => by simpa using {'cont0_run' if i == 0 else f'disp{i}_more'}" for i in range(0, depth + 1)])
zero_cases = "\n".join([f"    | {i} => by simpa using {'cont0_gap' if i == 0 else f'disp{i}_gap'}" for i in range(0, depth)])
disp_new_thms = f'''/-- The dispatch tower of this machine, depth {depth}. -/
def dispSt : ℕ → Fin n
  | {st_cases}

/-- The dispatch depth. -/
def DEPTH : ℕ := {depth}

def dtower : DTower machine DEPTH :=
  {{ st := dispSt, root := root, dag := dag0,
    one := fun i hi => by
      simp only [DEPTH] at hi
      interval_cases i <;> simp [dispSt, cont0_run, {", ".join(f"disp{i}_more" for i in range(1, depth + 1))}]
    zero := fun i hi => by
      simp only [DEPTH] at hi
      interval_cases i <;> simp [dispSt, cont0_gap, {", ".join(f"disp{i}_gap" for i in range(1, depth))}]
    turn := by simpa [dispSt] using disp{depth}_turn
    rgap := root_gap
    rmark := root_mark }}

/-- **Dispatch, end to end, on this machine.** -/
theorem dispatch_full_run (l : List (Fin 2)) (b i : ℕ) (hb : DEPTH + 2 ≤ b)
    (hlen : b + i < (List.replicate b (0 : Fin 2) ++ l).length)
    (hmark : l.getD 0 default = 1) (hl0 : 0 < l.length)
    (hsafe : ∀ s', s' ≤ i → dcount (List.replicate b (0 : Fin 2) ++ l) 0 (b + i) s' ≤ DEPTH) :
    ReachesM machine ⟨cont0, tapeAt (List.replicate b 0 ++ l) (b + i)⟩
      ⟨dag0, tapeAt (List.replicate b 0 ++ l) (b + 1)⟩ :=
  dispatch_full_d machine dtower l b i hb hlen hmark hl0 hsafe

'''
out = out.replace(disp_thms, disp_new_thms)

# in the cycle theorems: `5 ≤ b` -> `DEPTH + 2 ≤ b`; `hsafe_cycle X` -> `hsafe_cycle_d DEPTH X`;
# `IPSafe` -> `IPSafeD DEPTH`; `hsafe_of_IPSafe` -> `hsafe_of_IPSafeD DEPTH`; `< 5` in hsafe -> `≤ DEPTH`
out = out.replace("(hb : 5 ≤ b)", "(hb : DEPTH + 2 ≤ b)")
out = re.sub(r"\(b \+ X\.length\) s' < 5\)", "(b + X.length) s' ≤ DEPTH)", out)
out = re.sub(r"\(b \+ \(X\.length - 1\)\)\s*s' < 5\)", "(b + (X.length - 1)) s' ≤ DEPTH)", out)
out = out.replace("(hsafe : IPSafe ", "(hsafe : IPSafeD DEPTH ")
out = out.replace("hsafe_of_IPSafe X", "hsafe_of_IPSafeD DEPTH X")
out = out.replace("hsafe_cycle X", "hsafe_cycle_d DEPTH X")
out = out.replace("hsafe_cycle [0]", "hsafe_cycle_d DEPTH [0]")
out = out.replace("(hsafe : IPSafe (descend X))", "(hsafe : IPSafeD DEPTH (descend X))")
out = out.replace("hsafe_of_IPSafe (descend X)", "hsafe_of_IPSafeD DEPTH (descend X)")

# break tower depth: Markov's is 4; read this machine's
brk_max = max(int(nm.split(".")[-1]) for nm in namesnew if nm.startswith("6.break."))
brk_defs = block("/-- `6.break.2 … 6.break.4`. -/", "theorem brk_erase_all", out)
brk_new = f"/-- `6.break.2 … 6.break.{brk_max}`. -/\n"
for i in range(2, brk_max + 1):
    brk_new += f"def brk{i} : Fin n := ⟨{idxnew[f'6.break.{i}']}, by decide⟩\n"
brk_new += "/-- The break states as a tower indexed by level. -/\ndef brkSt : ℕ → Fin n\n  | " + " | ".join(
    ["0 => brk0", "1 => brk1"] + [f"{i} => brk{i}" for i in range(2, brk_max)] + [f"_ => brk{brk_max}"]) + "\n\n"
out = out.replace(brk_defs, brk_new)
out = out.replace("theorem brk_erase_all : ∀ i, i ≤ 4 →", f"theorem brk_erase_all : ∀ i, i ≤ {brk_max} →")
out = out.replace("theorem brk_drop_all : ∀ i, i < 4 →", f"theorem brk_drop_all : ∀ i, i < {brk_max} →")
out = out.replace("def tower : BreakTower machine 4 :=", f"def tower : BreakTower machine {brk_max} :=")
out = out.replace("/-- **`break.4`, the five-level exit.** Used at four points of the program (`node_018.1`'s cdr):\nerase five levels of the pointer and flip the car-bit above them. -/",
                  f"/-- `break.{brk_max}`, the deepest exit. -/")
out = re.sub(r"theorem brk4_run \(ms : List ℕ\) \(hms : ms\.length = 5\)", f"theorem brk{brk_max}_run (ms : List ℕ) (hms : ms.length = {brk_max + 1})", out)
out = out.replace("      ⟨brk4, tapeAt (tape (levels X ms) z regs sel) (levels X ms).length⟩", f"      ⟨brk{brk_max}, tapeAt (tape (levels X ms) z regs sel) (levels X ms).length⟩")
out = out.replace("  breakk_run machine 4 tower ms hms X z regs sel", f"  breakk_run machine {brk_max} tower ms hms X z regs sel")
out = out.replace("theorem cycle_break4 (X : List (Fin 2)) (ms : List ℕ) (hms : ms.length = 5)", f"theorem cycle_break{brk_max} (X : List (Fin 2)) (ms : List ℕ) (hms : ms.length = {brk_max + 1})")
out = out.replace("    (hq : machine q 1 = some (brk4, ⟨Dir.left, 0⟩))", f"    (hq : machine q 1 = some (brk{brk_max}, ⟨Dir.left, 0⟩))")
out = out.replace("  have h2 := step_write_left machine q brk4 _ (1 + L.length) hlt (by omega) 0", f"  have h2 := step_write_left machine q brk{brk_max} _ (1 + L.length) hlt (by omega) 0")
out = out.replace("  have h3 := brk4_run ms hms X (z + 1) regs sel", f"  have h3 := brk{brk_max}_run ms hms X (z + 1) regs sel")

hdr_note = f"""/-!
# The compiler framework on the {mname[1:]}-state {problem} machine -- GENERATED

Instantiated from `Markov/Framework156.lean` by `tools/instantiate_framework.py`: the same
proofs, with state indices re-derived by name, a dispatch tower of depth {depth} and a break
tower of depth {brk_max}. Do not edit by hand.
-/

"""
out = out.replace(f"import BBLadder.{problem}.Machine{mname[1:]}\n", f"import BBLadder.{problem}.Machine{mname[1:]}\n\n{hdr_note}", 1)
open(f"lean/BBLadder/{problem}/Framework{mname[1:]}.lean", "w", encoding="utf-8").write(out)
print("written; depth", depth, "break", brk_max)


# ------------------------------------------------------------------ Abstract<N> and Iterate<N>
def instantiate_textual(src_path, dst_path, extra=()):
    t = open(src_path, encoding="utf-8").read()
    t = t.replace("BBLadder.Markov.", f"BBLadder.{problem}.")
    t = re.sub(r"M156", mname, t)
    t = re.sub(r"F156", f"F{mname[1:]}", t)
    t = t.replace("156", mname[1:])
    t = t.replace("(hsafe : IPSafe X)", "(hsafe : IPSafeD DEPTH X)")
    t = t.replace("(hsafe : IPSafe (descend X))", "(hsafe : IPSafeD DEPTH (descend X))")
    t = t.replace(" 5 (le_refl _) ", " (DEPTH + 2) (le_refl _) ")
    t = t.replace("(hsafe_cycle X (z - 1) _ _ 5 hsafe)", "(hsafe_cycle_d DEPTH X (z - 1) _ _ (DEPTH + 2) hsafe)")
    t = t.replace("(hsafe_cycle X _ _ _ 5 hsafe)", "(hsafe_cycle_d DEPTH X _ _ _ (DEPTH + 2) hsafe)")
    for a, b in extra:
        t = t.replace(a, b)
    open(dst_path, "w", encoding="utf-8").write(t)

instantiate_textual("lean/BBLadder/Markov/Abstract156.lean", f"lean/BBLadder/{problem}/Abstract{mname[1:]}.lean",
                    extra=[("hms : ms.length = 5", f"hms : ms.length = {brk_max + 1}")] if brk_max != 4 else [])
record = sys.argv[4] if len(sys.argv) > 4 else "R10"
instantiate_textual("lean/BBLadder/Markov/Iterate156.lean", f"lean/BBLadder/{problem}/Iterate{mname[1:]}.lean",
                    extra=[("R10", record)])
print("wrote Abstract/Iterate")
