"""Generate lean/BBLadder/Markov/Loops156.lean: for every simple `while_decnz` loop of the compiled program, its register-level effect from the loop head to the loop exit.

A simple loop is a `dec` site whose success branch returns to the site through `inc`/`cont` sites only. Its body effect is a fixed record update (the decrement plus the increments); `RAt.while_dec` iterates it `R.r` times and `<loop>_zero` takes the exit.
"""
import json, sys, collections, os
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbcfg import C, FIELD as _REG, RECORD, NS, FNS, SUFFIX, LEAN_DIR, JSON
cfg = json.load(open(JSON("cfg")))
ZOUT = json.load(open(JSON("zouts")))


def zsub(expr, zterm):
    """Substitute the input gap `zterm` for `z` in a node's output-gap expression."""
    return "(" + expr.replace("z", f"({zterm})", 1) + ")" if expr.startswith("z") else expr
nodes, lab = cfg["nodes"], cfg["labels"]
REG = _REG
FIELDS = ["z", "d0", "d", "c", "e0", "g", "e", "hr", "f", "s"]


def L(bits):
    return "[" + ", ".join(bits) + "]"


def path_back(D):
    p = nodes[D]["succ"]["pos"]; body = []
    while True:
        n = nodes[p]
        if p == D:
            return body
        if n["kind"] not in ("inc", "cont1", "cont0"):
            return None
        body.append(p); p = n["succ"]["next"]


out = []
loops = []
for P, n in nodes.items():
    if n["kind"] != "dec":
        continue
    body = path_back(P)
    if body is None:
        continue
    r = REG[n["reg"]]
    incs = collections.Counter(REG[nodes[q]["reg"]] for q in body if nodes[q]["kind"] == "inc")
    assert r not in incs, (P, r, incs)
    name = lab[P]
    # the body effect as a record update
    upd = [f"{r} := R.{r} - 1"] + [f"{fld} := R.{fld} + {k}" for fld, k in incs.items()]
    f_body = "{R with " + ", ".join(upd) + "}"
    # closed form after n iterations
    upd_n = [f"{r} := R.{r} - n"] + [f"{fld} := R.{fld} + {k} * n" for fld, k in incs.items()]
    f_n = "{R with " + ", ".join(upd_n) + "}"
    upd_tot = [f"{r} := 0"] + [f"{fld} := R.{fld} + {k} * R.{r}" for fld, k in incs.items()]
    f_tot = "{R with " + ", ".join(upd_tot) + "}"
    exit_ptr = n["succ"]["zero"]
    # ---- body lemma: chain P --pos--> body... --> P
    steps = [f"  refine RAt_of_step (fun z hz => ?_) |>.trans ?_"]
    # Simpler: build the chain directly as AReaches with explicit z, then package.
    chain = [(P, "pos")] + [(q, None) for q in body]
    lines = [f"/-- `{name}`: one iteration of `while {r} ≠ 0 {{{', '.join(f'{k}+={v}' for k,v in incs.items()) or 'skip'}}}`. -/",
             f"theorem {name}_body (R : {RECORD}) (h : 1 ≤ R.{r}) : RAt {L(P)} R {L(P)} {f_body} := by",
             "  intro z hz",
             f"  refine ⟨_, ?_, ?_⟩",
             "  · omega",
             "  · "]
    # We need the z after the whole chain to state the existential; easier: use `exists` via refine with the final AReaches built by a trans chain where each node lemma's z is a metavariable... Lean needs the z' term. Compute it symbolically? Each node lemma's target z is an explicit expression in its input z. Generate nested applications instead:
    # AReaches.trans (Nodes.N_pos R z h hg) (AReaches.trans (Nodes.Nx R' z1 hg1) ...) with R', z1 as the lemma outputs. We avoid writing z1 by using `_` and letting unification fill; but `hg` obligations need `by omega` which needs the z1 term known -- unification supplies it before elaborating the tactic block? Tactic blocks are elaborated last, so `_` gets unified from the previous lemma's conclusion. Use this.
    body_term = None
    # Build from the end: AReaches.refl is the tail.
    apps = []
    cur_R = "R"
    cur_z = "z"
    for i, (q, br) in enumerate(chain):
        nd = nodes[q]
        if br == "pos":
            apps.append(f"(Nodes.{lab[q]}_pos {cur_R} ({cur_z}) h (by gap)).toAReaches")
            cur_R = f"{{{cur_R} with {REG[nd['reg']]} := {cur_R}.{REG[nd['reg']]} - 1}}"
            cur_z = zsub(ZOUT[lab[q] + "_pos"], cur_z)
        elif nd["kind"] == "inc":
            apps.append(f"(Nodes.{lab[q]} {cur_R} ({cur_z}) (by gap)).toAReaches")
            cur_R = f"{{{cur_R} with {REG[nd['reg']]} := {cur_R}.{REG[nd['reg']]} + 1}}"
            cur_z = zsub(ZOUT[lab[q]], cur_z)
        else:
            apps.append(f"(Nodes.{lab[q]} {cur_R} ({cur_z}) (by gap)).toAReaches")
            cur_z = zsub(ZOUT[lab[q]], cur_z)
    term = "AReaches.refl _"
    for a in reversed(apps):
        term = f"{a}.trans ({term})"
    lines = [f"/-- `{name}`: one iteration of `while {r} ≠ 0 {{{', '.join(f'{k}+={v}' for k,v in incs.items()) or 'skip'}}}`. -/",
             f"theorem {name}_body (R : {RECORD}) (h : 1 ≤ R.{r}) : RAt {L(P)} R {L(P)} {f_body} := by",
             "  intro z hz",
             f"  have hc := {term}",
             "  exact ⟨_, by gap, hc⟩"]
    out.append("\n".join(lines) + "\n")
    # ---- iterate + exit
    lines = [f"/-- `{name}`: the whole loop, head to exit: `{r} := 0`{''.join(f', `{k} += {v}·{r}`' for k,v in incs.items())}. -/",
             f"theorem {name}_loop (R : {RECORD}) : RAt {L(P)} R {L(exit_ptr)} {f_tot} := by",
             f"  have hiter := RAt.while_dec {L(P)} (fun R => {f_body}) (fun R => R.{r}) (fun R => rfl) (fun R h => {name}_body R h) R",
             f"  have hclosed : ∀ n, (fun R : {RECORD} => {f_body})^[n] R = {f_n} := by",
             "    intro n",
             "    induction n with",
             "    | zero => simp",
             "    | succ n ih =>",
             "      rw [Function.iterate_succ_apply', ih]",
             f"      simp only [{RECORD}.mk.injEq, true_and, and_true]",
             "      omega",
             "  rw [hclosed, Nat.sub_self] at hiter",
             "  obtain ⟨h1, -⟩ := hiter",
             f"  refine h1.trans ?_",
             "  intro z hz",
             f"  have hc := (Nodes.{name}_zero {f_tot} z rfl (by gap)).toAReaches",
             "  exact ⟨_, by gap, hc⟩"]
    out.append("\n".join(lines) + "\n")
    loops.append(name)

hdr = f'''import {NS}.Iterate{SUFFIX}

/-!
# The simple loops of the compiled program -- GENERATED

For each `while r ≠ 0 {{{{ r -= 1; incs }}}}` loop of the compiled program: one iteration as an
`RAt` from the loop head to itself (`<N>_body`), and the whole loop from head to exit with its
closed-form effect (`<N>_loop`). Generated by `tools/gen_loops156.py`.
-/

namespace {FNS}

open Multi Multi.Framework

/-- Packaging an explicit-gap chain as `RAt`: the chain's final gap is whatever it is, and the
invariant follows from the pointer-length bookkeeping. -/
theorem AReaches.cast {{a b b' : ACfg}} (h : AReaches a b) (e : b = b') : AReaches a b' := e ▸ h

/-- Discharge a gap-invariant side condition `k + z' ≥ 51` from the hypothesis `hz` in context. -/
macro "gap" : tactic => `(tactic| (simp only [List.length_cons, List.length_nil] at *; omega))

'''
open(f"{LEAN_DIR}/Loops{SUFFIX}.lean", "w", encoding="utf-8").write(hdr + "\n".join(out) + f"\nend {FNS}\n")
print(len(loops), "loops:", " ".join(loops))
