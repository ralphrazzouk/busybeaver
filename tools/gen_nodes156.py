"""Generate lean/BBRank/Markov/Nodes156.lean: one register-level lemma per instruction site of the 156-state Markov machine, from lean/cfg156.json (tools/cfg156.py).

Each lemma says: from the dispatch point with written pointer P, gap z with |P| + z >= 51, and registers R : {RECORD} with nothing selected, the machine reaches the dispatch point at the successor pointer with the register effect, in AReaches. Every table fact the lemma needs (the DAG walk's endpoint and transparency, the exit row, IPSafe) is emitted here and proved by native_decide / decide, so this file does not depend on Table156.

Register instruction at site P (kind inc/dec on register r):
    written P  --descend k0-->  walked W0 = P 0^k0     (SEL from nothing selected)
    W0 1, W0 11, ...                                   (further SELs, one per register)
    Wn = X 0 1^m                                       (the op; entered on the cdr)
    next written pointer: X 1 (success) or X' 1 (decnz zero, X = X' 0 1^m1)
Control exit at site P (kind cont0/cont1/brk1/brk4): the walk reads P itself; its last cell is the cdr into the exit state.
"""
import json, re, sys, os
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, "src"); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbcfg import C, NREG, FIELD as _FIELD, RECORD, NS, FNS, SUFFIX, LEAN_DIR, JSON, SAFE
from bb.nqltm import NqlMachine

cfg = json.load(open(JSON("cfg")))
nodes, labels = cfg["nodes"], cfg["labels"]
m = NqlMachine.load(C["tm"])
tnames, table = m.names, m.table
names = re.search(r'\("(.*?)"\.splitOn', open(f"{LEAN_DIR}/Machine{SUFFIX}.lean", encoding="utf-8").read(), re.S).group(1).split()
assert names == tnames, "state order differs between Machine156.lean and the .tm"
IDX = {n: i for i, n in enumerate(names)}
FIELD = _FIELD
EXIT_STATE = {"cont0": "cont0", "cont1": "cont1", "cont2": "cont2", **{f"brk{j}": f"brk{j}" for j in range(0, 10)}}


def L(bits):
    return "[" + ", ".join(bits) + "]"


def strip_levels(P, k):
    ms = []
    s = P
    for _ in range(k):
        m_ = len(s) - len(s.rstrip("1"))
        s = s[: len(s) - m_]
        assert s[-1] == "0"
        s = s[:-1]
        ms.append(m_)
    return s, ms[::-1]


def is_dag(i):
    return i >= 0 and (not names[i][0].isdigit() or names[i].startswith("3."))


def walk(W):
    """Node reached by following W from main().0 through DAG nodes only (asserts all are DAG)."""
    q = IDX["main().0"]
    for b in W:
        w0, d0, n0, w1, d1, n1 = table[q]
        q = n0 if b == "0" else n1
        assert is_dag(q), (W, names[q])
    return q


def walk_into(W):
    """Node reached by W where the last cell's transition leaves the DAG (into an instruction)."""
    q = walk(W[:-1])
    w0, d0, n0, w1, d1, n1 = table[q]
    return n0 if W[-1] == "0" else n1


# ------------------------------------------------------------------ facts
facts = []          # lean lines
fact_of = {}        # key -> name


def sel_fact(W):
    """SEL: dagWalk W = some q, q transparent along W, machine q 0 = sel, IPSafe W."""
    key = ("sel", W)
    if key in fact_of:
        return fact_of[key]
    nm = f"s{len(fact_of)}"
    fact_of[key] = nm
    # the walk proper covers all but the last cell; the last cell (a 0) is the car into 1.sel
    assert W[-1] == "0"
    V = W[:-1]
    q = walk(V)
    assert names[table[q][2]] == "1.sel", (W, names[table[q][2]])
    facts.extend([f"theorem {nm}_path : dagPathB machine dag0 {L(V)} = true := by native_decide",
              f"theorem {nm}_walk : dagWalk machine dag0 {L(V)} = some ⟨{q}, by decide⟩ := by native_decide",
              f"theorem {nm}_row : machine ⟨{q}, by decide⟩ 0 = some (sel, ⟨Dir.right, 0⟩) := by native_decide",
              f"theorem {nm}_safe : {SAFE} {L(V)} := by decide", ""])
    return nm


def op_fact(W, X, X2=None):
    """INC/DECNZ entered on the cdr: dagWalk W = some inc/dec; IPSafe X (and X2 for the zero branch)."""
    key = ("op", W)
    if key in fact_of:
        return fact_of[key]
    nm = f"o{len(fact_of)}"
    fact_of[key] = nm
    q = walk_into(W)
    st = {"1.inc": "inc", "1.decnz": "dec"}[names[q]]
    facts.extend([f"theorem {nm}_path : dagPathB machine dag0 {L(W)} = true := by native_decide",
              f"theorem {nm}_walk : dagWalk machine dag0 {L(W)} = some {st} := by native_decide",
              f"theorem {nm}_safe : {SAFE} {L(X)} := by decide"])
    if X2 is not None:
        facts.append(f"theorem {nm}_safe2 : {SAFE} {L(X2)} := by decide")
    facts.append("")
    return nm


def exit_fact(P, kind, X):
    """Control exit read on P's last cell: dagWalk (P minus last) = some q, machine q 1 = exit, IPSafe X."""
    key = ("exit", P)
    if key in fact_of:
        return fact_of[key]
    nm = f"x{len(fact_of)}"
    fact_of[key] = nm
    W = P[:-1]
    q = walk(W)
    exp = {"cont0": "6.continue.0", "cont1": "6.continue.1", "cont2": "6.continue.2"}.get(kind, "6.break." + kind[3:] if kind.startswith("brk") else None)
    assert names[table[q][5]] == exp, P
    facts.extend([f"theorem {nm}_path : dagPathB machine dag0 {L(W)} = true := by native_decide",
              f"theorem {nm}_walk : dagWalk machine dag0 {L(W)} = some ⟨{q}, by decide⟩ := by native_decide",
              f"theorem {nm}_row : machine ⟨{q}, by decide⟩ 1 = some ({EXIT_STATE[kind]}, ⟨Dir.left, 0⟩) := by native_decide",
              f"theorem {nm}_safe : {SAFE} {L(X)} := by decide", ""])
    return nm


# ------------------------------------------------------------------ node lemmas
lemmas = []
zouts = {}
for P, n in nodes.items():
    lab = labels[P]
    kind = n["kind"]
    if kind == "halt":
        continue
    if kind in ("inc", "dec"):
        walked, opW, reg = n["walked"], n["op_walked"], n["reg"]
        fld = FIELD[reg]
        # AStep.sel's pointer is the pointer *before* the car-descent: walked[i][:-1].
        V = [W[:-1] for W in walked]
        k0 = len(V[0]) - len(P)
        assert V[0] == P + "0" * k0, (P, walked[0])
        body = []
        z_expr = "z"
        if k0:
            body.append(f"  refine AReachesPos.descend (X := {L(P)}) (k := {k0}) (by omega) ?_")
            body.append("  simp only [List.replicate, List.cons_append, List.nil_append, List.append_nil]")
            z_expr = f"z - {k0}"
        sel = NREG
        for i, W in enumerate(walked):
            fw = sel_fact(W)
            if i == 0:
                body.append(f"  refine AReachesPos.step (astep_selfirst_idx {L(V[i])} ({z_expr}) R.toList (by simp) _ (by omega)\n    {fw}_path {fw}_walk {fw}_row {fw}_safe) ?_")
                body.append(f"  rw [{RECORD}.toList_length]")
                sel = 201
            else:
                body.append(f"  refine AReaches.step (astep_sel_idx {L(V[i])} ({z_expr}) R.toList {sel - 1} (by simp) _ (by omega)\n    {fw}_path {fw}_walk {fw}_row {fw}_safe) ?_")
                sel -= 1
            z_expr = f"{z_expr} - 1"
            if i + 1 < len(walked):
                assert V[i + 1] == V[i] + "1", (P, i, V)
        assert sel == reg, (P, sel, reg)
        m_ = len(opW) - len(opW.rstrip("1"))
        X = opW[: len(opW) - m_ - 1]
        assert opW == X + "0" + "1" * m_ and opW == V[-1] + "1", (P, opW, V[-1])
        head = f"  rw [show ({L(V[-1])} ++ [1] : List (Fin 2)) = descend {L(X)} ++ List.replicate {m_} 1 by simp [descend]]"
        if kind == "inc":
            fw = op_fact(opW, X)
            succ = n["succ"]["next"]
            assert succ == X + "1"
            b = body + [head,
                        f"  refine AReaches.step (astep_inc_idx {L(X)} {m_} ({z_expr}) R.toList {reg} (by omega) (by simp) (by omega)\n    {fw}_path {fw}_walk {fw}_safe) ?_",
                        f"  rw [upd_{fld}, {RECORD}.toList_length]",
                        "  exact AReaches.refl _"]
            zouts[lab] = f"{z_expr} + {m_}"
            lemmas.append(
                f"/-- `{lab}`: `{fld} += 1` at `{P}`. -/\n"
                f"theorem {lab} (R : {RECORD}) (z : ℕ) (hg : {len(P)} + z ≥ 51) :\n"
                f"    AReachesPos ⟨{L(P)}, z, R.toList, NREG⟩\n"
                f"      ⟨{L(succ)}, {z_expr} + {m_}, {RECORD}.toList {{R with {fld} := R.{fld} + 1}}, NREG⟩ := by\n"
                + "\n".join(b) + "\n")
        else:
            X2, ms = strip_levels(X, 1)
            m1 = ms[0]
            fw = op_fact(opW, X, X2)
            succ_pos, succ_zero = n["succ"]["pos"], n["succ"]["zero"]
            assert succ_pos == X + "1" and succ_zero == X2 + "1", (P, succ_pos, succ_zero, X, X2)
            bpos = body + [head,
                           f"  refine AReaches.step (astep_dec_idx {L(X)} {m_} ({z_expr}) R.toList {reg} (by omega) (by simp)\n    (by rw [getD_{fld}]; exact h) (by omega) {fw}_path {fw}_walk {fw}_safe) ?_",
                           f"  rw [upd_{fld}, {RECORD}.toList_length]",
                           "  exact AReaches.refl _"]
            zouts[lab + "_pos"] = f"{z_expr} + 1 + {m_}"
            lemmas.append(
                f"/-- `{lab}` (register non-zero): `{fld} -= 1` at `{P}`. -/\n"
                f"theorem {lab}_pos (R : {RECORD}) (z : ℕ) (h : 1 ≤ R.{fld}) (hg : {len(P)} + z ≥ 51) :\n"
                f"    AReachesPos ⟨{L(P)}, z, R.toList, NREG⟩\n"
                f"      ⟨{L(succ_pos)}, {z_expr} + 1 + {m_}, {RECORD}.toList {{R with {fld} := R.{fld} - 1}}, NREG⟩ := by\n"
                + "\n".join(bpos) + "\n")
            bzero = body + [head,
                            f"  rw [show (descend {L(X)} ++ List.replicate {m_} 1 : List (Fin 2))\n      = descend (descend {L(X2)} ++ List.replicate {m1} 1) ++ List.replicate {m_} 1 by simp [descend]]",
                            f"  refine AReaches.step (astep_decz_idx {L(X2)} {m1} {m_} ({z_expr}) R.toList {reg} (by omega) (by simp)\n    (by rw [getD_{fld}]; exact h) (by omega) (by simpa [descend] using {fw}_path)\n    (by simpa [descend] using {fw}_walk) {fw}_safe2) ?_",
                            f"  rw [{RECORD}.toList_length]",
                            "  exact AReaches.refl _"]
            zouts[lab + "_zero"] = f"{z_expr} + 1 + {m_} + 1 + {m1}"
            lemmas.append(
                f"/-- `{lab}` (register zero): the loop exit at `{P}`. -/\n"
                f"theorem {lab}_zero (R : {RECORD}) (z : ℕ) (h : R.{fld} = 0) (hg : {len(P)} + z ≥ 51) :\n"
                f"    AReachesPos ⟨{L(P)}, z, R.toList, NREG⟩\n"
                f"      ⟨{L(succ_zero)}, {z_expr} + 1 + {m_} + 1 + {m1}, R.toList, NREG⟩ := by\n"
                + "\n".join(bzero) + "\n")
    else:
        assert n["op_walked"] == P, (P, n["op_walked"])
        succ = n["succ"]["next"]
        if kind == "cont1":
            X = P[:-2]
            assert P == X + "11"
            fw = exit_fact(P, kind, X)
            k = len(X) - len(succ)
            assert X == succ + "0" * k
            body = [f"  refine AReachesPos.step (AStep.cont1 {L(X)} z R.toList NREG _ (by omega) (by simp)\n    {fw}_path {fw}_walk {fw}_row {fw}_safe) ?_"]
            zout = "z + 2"
        elif kind == "cont2":
            X = P[:-4]
            assert P == X + "1011"
            fw = exit_fact(P, kind, X)
            k = len(X) - len(succ)
            assert X == succ + "0" * k
            body = [f"  refine AReachesPos.step (AStep.cont2 {L(X)} z R.toList NREG _ (by omega)\n    {fw}_path {fw}_walk {fw}_row {fw}_safe) ?_"]
            zout = "z + 4"
        elif kind == "cont0":
            X = P[:-1]
            fw = exit_fact(P, kind, X)
            k = len(X) - len(succ)
            assert X == succ + "0" * k
            body = [f"  refine AReachesPos.step (AStep.cont0 {L(X)} z R.toList NREG _ (by omega)\n    {fw}_path {fw}_walk {fw}_row {fw}_safe) ?_"]
            zout = "z + 1"
        elif kind == "brk1":
            X, ms = strip_levels(P[:-1], 2)
            assert succ == X + "1"
            k = 0
            fw = exit_fact(P, kind, X)
            body = [f"  rw [show ({L(P)} : List (Fin 2)) = levels {L(X)} [{ms[0]}, {ms[1]}] ++ [1] by simp [levels, descend]]",
                    f"  refine AReachesPos.step (AStep.brk1 {L(X)} {ms[0]} {ms[1]} z R.toList NREG _ (by omega)\n    (by simpa [levels, descend] using {fw}_path) (by simpa [levels, descend] using {fw}_walk)\n    {fw}_row {fw}_safe) ?_"]
            zout = f"z + 1 + {ms[1]} + 1 + {ms[0]}"
        elif kind == "brk4":
            X, ms = strip_levels(P[:-1], 5)
            assert succ == X + "1"
            k = 0
            fw = exit_fact(P, kind, X)
            msL = "[" + ", ".join(map(str, ms)) + "]"
            body = [f"  rw [show ({L(P)} : List (Fin 2)) = levels {L(X)} {msL} ++ [1] by simp [levels, descend]]",
                    f"  refine AReachesPos.step (AStep.brk4 {L(X)} {msL} rfl z R.toList NREG _ (by omega)\n    (by simpa [levels, descend] using {fw}_path) (by simpa [levels, descend] using {fw}_walk)\n    {fw}_row {fw}_safe) ?_"]
            zout = f"z + 1 + 5 + {sum(ms)} - 1"
        elif kind.startswith("brk"):
            j = int(kind[3:])
            X, ms = strip_levels(P[:-1], j + 1)
            assert succ == X + "1"
            k = 0
            fw = exit_fact(P, kind, X)
            msL = "[" + ", ".join(map(str, ms)) + "]"
            body = [f"  rw [show ({L(P)} : List (Fin 2)) = levels {L(X)} {msL} ++ [1] by simp [levels, descend]]",
                    f"  refine AReachesPos.step (AStep.brkK {j} (by omega) {L(X)} {msL} rfl z R.toList NREG _ (by omega)\n    (by simpa [levels, descend] using {fw}_path) (by simpa [levels, descend] using {fw}_walk)\n    (by simpa [brkSt] using {fw}_row) {fw}_safe) ?_"]
            zout = f"z + 1 + {j + 1} + {sum(ms)} - 1"
        else:
            raise SystemExit(kind)
        if k:
            body.append(f"  rw [show ({L(X)} : List (Fin 2)) = {L(succ)} ++ List.replicate {k} 0 by simp,\n    show ({zout}) = ({zout} + {k}) - {k} by omega]")
            body.append(f"  exact AReaches.ascend (X := {L(succ)}) (k := {k}) (by omega) (AReaches.refl _)")
            zout = f"{zout} + {k}"
        else:
            body.append("  exact AReaches.refl _")
        zouts[lab] = zout
        lemmas.append(
            f"/-- `{lab}`: `{kind}` at `{P}`. -/\n"
            f"theorem {lab} (R : {RECORD}) (z : ℕ) (hg : {len(P)} + z ≥ 51) :\n"
            f"    AReachesPos ⟨{L(P)}, z, R.toList, NREG⟩ ⟨{L(succ)}, {zout}, R.toList, NREG⟩ := by\n"
            + "\n".join(body) + "\n")

hdr = f'''import {NS}.Regs{SUFFIX}

/-!
# The 156-state Markov machine at the register level: every instruction site -- GENERATED

`tools/cfg156.py` explores every pointer the machine can hold at the dispatch point, from the
empty pointer, taking both branches of every `decnz`, using the transition table alone. This
file has one lemma per site: from written pointer `P` with gap `z` (`|P| + z ≥ 51`, the gap
invariant) and registers `R`, the machine reaches the successor site with the register effect.
The table facts each lemma needs are proved here by `native_decide`.

Generated by `tools/gen_nodes156.py`; do not edit by hand.
-/

namespace {FNS}.Nodes

open Multi Multi.Framework Turing {C['mname']} {C['fname']}

'''
open(f"{LEAN_DIR}/Nodes{SUFFIX}.lean", "w", encoding="utf-8").write(
    hdr + "/-! ## Table facts -/\n\n" + "\n".join(facts) + "\n/-! ## Sites -/\n\n" + "\n".join(lemmas)
    + f"\nend {FNS}.Nodes\n")
json.dump(zouts, open(JSON("zouts"), "w"))
print(len(lemmas), "lemmas,", len(fact_of), "walked pointers with facts")
