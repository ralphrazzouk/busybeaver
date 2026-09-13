"""Generate the hand lemmas for the flag-free subtraction loops: lean/BBRank/<Problem>/Hand<N>.lean.

A flag-free subtraction is the loop

    while small ≠ 0: small −= 1; s += 1; if big == 0 then leave else big −= 1; acc += 1

(`acc` optional). From its head `H` the generated lemmas are, per block:

    <base>_unit          one iteration with small, big ≥ 1
    <base>_complete      small ≤ big: the loop completes, small := 0, s += small, big −= small
    <base>_underflow     big < small: after `big` units the next small.decnz succeeds and big.decnz
                         fails; the machine follows the underflow path (control nodes, one simple
                         loop that clears or restores `s`) to the target pointer
    <base>_underflow_pos the same as an `RAtPos` (when a step consists of that lemma alone)

The unit path and the underflow path are walked in the CFG (lean/cfg<N>.json); the simple loop on
the underflow path is applied through its generated `Nk_loop` lemma (Loops<N>.lean), whose effect
must be `s := 0` (clear) or `s := 0, small := small + s` (restore).

    BBPROB=markov140 python tools/gen_hand.py
"""
import json, re, sys, os
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbcfg import C, FIELD, RECORD, NS, FNS, SUFFIX, LEAN_DIR, JSON

PROB = os.environ.get("BBPROB", "markov140")
SPECS = {
    # name, head node, small, big, acc (or None), target node label, pointer abbrevs to emit {abbrev: node}
    "markov140": dict(blocks=[
        dict(base="ystep", head="N49", small="e", big="g", acc="d", target="N42", head_abbrev="pY", target_abbrev="pX", pos=False),
        dict(base="xstep", head="N42", small="c", big="d", acc="d0", target="N1", head_abbrev="pX", target_abbrev="pRoundHead", pos=True),
    ], doc="`y`: `while e ≠ 0: e −= 1; s += 1; if g == 0 leave Y else g −= 1; d += 1` from `N49`; `x`: `while c ≠ 0: c −= 1; s += 1; if d == 0 leave the x-loop else d −= 1; d0 += 1` from `N42`. Each stops on underflow, clears `s` and leaves by `break.5`."),
    "legendre97": dict(blocks=[
        dict(base="step", head="N31", small="d", big="r", acc="t", target="N17", head_abbrev="pStep", target_abbrev="pDiv", pos=False),
    ], doc="`while d ≠ 0: d −= 1; s += 1; if r == 0 leave M else r −= 1; t += 1` from `N31`. On underflow `break.4` lands in the restore loop `N29` (`d := d + s`) and `continue.1` returns to the divisor loop head `N17`."),
    "weak_collatz101": dict(blocks=[
        dict(base="cmp", head="N27", small="n", big="t", acc="v", target="N10", head_abbrev="pCmp", target_abbrev="pLoopTop", pos=False),
    ], doc="The comparison `v = n` of the 101-state weak Collatz machine, after `t := v` (moved): `while n ≠ 0: n −= 1; s += 1; if t == 0 leave C else t −= 1; v += 1` from `N27`. On underflow (`v < n`) `break.3` lands in the restore loop `N43` (`n := n + s`) and `continue.1` returns to the loop head `N10`."),
    "oddperfect96": dict(blocks=[
        dict(base="step", head="N22", small="d", big="r", acc=None, target="N1", head_abbrev="pStep", target_abbrev="pDiv", pos=False),
        dict(base="fin", head="N3", small="n", big="sm", acc=None, target="N19", head_abbrev="pFinal", target_abbrev="pTail", pos=False),
    ], doc="`step`: `while d ≠ 0: d −= 1; s += 1; if r == 0 leave M else r −= 1` from `N22`; on underflow `break.3` lands in the restore loop `N31` (`d := d + s`) and `continue.1` returns to the divisor loop head `N1`. `fin`: `while n ≠ 0: n −= 1; s += 1; if sm == 0 leave F else sm −= 1` from `N3`; on underflow `break.2` leaves to the round tail `N19`."),
}
spec = SPECS[PROB]
cfg = json.load(open(JSON("cfg"))); nodes, lab = cfg["nodes"], cfg["labels"]; bl = {v: k for k, v in lab.items()}
L = lambda p: "[" + ", ".join(p) + "]"
P = lambda n: L(bl[n])
REG = lambda node: FIELD[nodes[bl[node]]["reg"]]
loops_src = open(f"{LEAN_DIR}/Loops{SUFFIX}.lean", encoding="utf-8").read()
LOOPS = {m.group(1): (m.group(2), m.group(3)) for m in re.finditer(
    r"^theorem (N\d+)_loop \(R : \w+\) : RAt \[[^\]]*\] R (\[[^\]]*\]) (\{R with [^}]*\})", loops_src, re.M)}


def succ(node, branch=None):
    n = nodes[bl[node]]
    if n["kind"] == "dec":
        return lab[n["succ"][branch]]
    return lab[n["succ"]["next"]]


def walk_unit(b):
    """From head.pos back to head: the increments and the big register's decrement."""
    path, cur = [], succ(b["head"], "pos")
    while cur != b["head"]:
        n = nodes[bl[cur]]
        if n["kind"] == "inc":
            path.append(("inc", cur, REG(cur))); cur = succ(cur)
        elif n["kind"] == "dec":
            assert REG(cur) == b["big"], (b, cur)
            path.append(("bigdec", cur, REG(cur))); cur = succ(cur, "pos")
        else:
            path.append(("ctl", cur, None)); cur = succ(cur)
    return path


def walk_under(b, bigdec):
    """From big.zero to the target: control nodes and one simple loop."""
    path, cur = [], succ(bigdec, "zero")
    while cur != b["target"]:
        n = nodes[bl[cur]]
        if n["kind"] == "dec":
            assert cur in LOOPS, f"{cur} is not a generated simple loop"
            path.append(("loop", cur))
            cur = lab[LOOPS[cur][0].strip("[]").replace(", ", "")]     # the loop's exit pointer
        else:
            assert n["kind"] != "inc", f"increment {cur} on an underflow path is unsupported"
            path.append(("ctl", cur)); cur = succ(cur)
    return path


def rec(b, small, s, big, acc):
    fields = [f"{b['small']} := {small}", f"s := {s}", f"{b['big']} := {big}"]
    if b["acc"]:
        fields.append(f"{b['acc']} := {acc}")
    return "{R with " + ", ".join(fields) + "}"


out = []
abbrevs = {}
for b in spec["blocks"]:
    abbrevs[b["head_abbrev"]] = P(b["head"]); abbrevs[b["target_abbrev"]] = P(b["target"])

for b in spec["blocks"]:
    base, sm, bg, ac = b["base"], b["small"], b["big"], b["acc"]
    H, T = b["head_abbrev"], b["target_abbrev"]
    unit = walk_unit(b)
    bigdec = next(c for k, c, _ in unit if k == "bigdec")
    under = walk_under(b, bigdec)
    loops = [c for k, c in under if k == "loop"]
    assert len(loops) <= 1, under
    # no loop on the underflow path: `s` is left dirty (the effect keeps s := s + big + 1)
    restore = False
    dirty = not loops
    if loops:
        ltarget, leffect = LOOPS[loops[0]]
        restore = f"{sm} := R.{sm} + 1 * R.s" in leffect
        assert leffect in (f"{{R with s := 0}}", f"{{R with s := 0, {sm} := R.{sm} + 1 * R.s}}"), leffect
    F = f"{base}F"
    unit_rec = rec(b, f"R.{sm} - 1", "R.s + 1", f"R.{bg} - 1", f"R.{ac} + 1" if ac else None)
    # ---- unit
    lines = [f"theorem {base}_unit (R : {RECORD}) (hs : 1 ≤ R.{sm}) (hb : 1 ≤ R.{bg}) :",
             f"    RAt {H} R {H} {unit_rec} := by"]
    cur_rec = {sm: f"R.{sm} - 1", "s": "R.s", bg: f"R.{bg}"}
    if ac: cur_rec[ac] = f"R.{ac}"
    def cur():
        return rec(b, cur_rec[sm], cur_rec["s"], cur_rec[bg], cur_rec.get(ac))
    prev_ptr = H
    lines.append(f"  have h1 : RAt {H} R {P(unit[0][1])} {cur()} :=")
    lines.append(f"    fun z hz => ⟨_, by gap, (Nodes.{b['head']}_pos R z hs (by gap)).toAReaches⟩")
    k = 2
    for i, (kind, node, reg) in enumerate(unit):
        nxt = P(unit[i + 1][1]) if i + 1 < len(unit) else H
        before = cur()
        if kind == "inc":
            cur_rec[reg] = f"{cur_rec[reg]} + 1"
            lines.append(f"  have h{k} : RAt _ {before} {nxt} {cur()} :=")
            lines.append(f"    fun z hz => ⟨_, by gap, (Nodes.{node} _ z (by gap)).toAReaches⟩")
        elif kind == "bigdec":
            cur_rec[bg] = f"R.{bg} - 1"
            lines.append(f"  have h{k} : RAt _ {before} {nxt} {cur()} :=")
            lines.append(f"    fun z hz => ⟨_, by gap, (Nodes.{node}_pos _ z (by show 1 ≤ R.{bg}; exact hb) (by gap)).toAReaches⟩")
        else:
            lines.append(f"  have h{k} := node_rat (R := {before}) (P' := {nxt}) (fun z hz => Nodes.{node} _ z (by gap)) (fun z hz => by gap)")
        k += 1
    chain = "h1"
    for j in range(2, k):
        chain = f"({chain}.trans h{j})"
    lines.append(f"  exact {chain}")
    out.append("\n".join(lines))
    # ---- iterate
    iter_rec = rec(b, f"R.{sm} - j", "R.s + j", f"R.{bg} - j", f"R.{ac} + j" if ac else None)
    out.append(f'''def {F} (R : {RECORD}) : {RECORD} := {unit_rec}

theorem {F}_iter (R : {RECORD}) : ∀ j, {F}^[j] R = {iter_rec} := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [{F}, {RECORD}.mk.injEq, true_and, and_true]
    omega''')
    # ---- complete
    comp_rec = rec(b, "0", f"R.s + R.{sm}", f"R.{bg} - R.{sm}", f"R.{ac} + R.{sm}" if ac else None)
    out.append(f'''/-- `{sm} ≤ {bg}`: the subtraction completes at the head with `{sm} = 0`. -/
theorem {base}_complete (R : {RECORD}) (hle : R.{sm} ≤ R.{bg}) :
    RAt {H} R {H} {comp_rec} := by
  have hit := RAt.iterate {H} {F} (fun R => 1 ≤ R.{sm} ∧ 1 ≤ R.{bg})
    (fun R hg => {base}_unit R hg.1 hg.2) R.{sm} R (fun k hk => by
      rw [{F}_iter]; exact ⟨by show 1 ≤ R.{sm} - k; omega, by show 1 ≤ R.{bg} - k; omega⟩)
  rw [{F}_iter, Nat.sub_self] at hit
  exact hit''')
    # ---- underflow (RAt, and RAtPos)
    acc_f = f"R.{ac} + R.{bg}" if ac else None
    r0 = rec(b, f"R.{sm} - R.{bg}", f"R.s + R.{bg}", "0", acc_f)
    r1 = rec(b, f"R.{sm} - R.{bg} - 1", f"R.s + R.{bg}", "0", acc_f)
    r2 = rec(b, f"R.{sm} - R.{bg} - 1", f"R.s + R.{bg} + 1", "0", acc_f)
    final = rec(b, f"R.{sm} + R.s" if restore else f"R.{sm} - R.{bg} - 1", f"R.s + R.{bg} + 1" if dirty else "0", "0", acc_f)
    # the unit path up to the big register's decrement is the failing iteration's prefix
    prefix = unit[: next(i for i, (kk, _, _) in enumerate(unit) if kk == "bigdec")]
    # nodes: head_pos -> prefix (incs of s only) -> bigdec_zero -> under path
    for pos in ([False, True] if b["pos"] else [False]):
        name = f"{base}_underflow" + ("_pos" if pos else "")
        kind = "RAtPos" if pos else "RAt"
        lines = [f"/-- `{bg} < {sm}`: after `{bg}` units the next `{sm}.decnz` succeeds and `{bg}.decnz` fails; the machine " +
                 ("restores `" + sm + "` from `s`" if restore else "leaves `s` as it is" if dirty else "clears `s`") + f" and reaches `{T}`. -/",
                 f"theorem {name} (R : {RECORD}) (hlt : R.{bg} < R.{sm}) :",
                 f"    {kind} {H} R {T} {final} := by",
                 f"  have hit := RAt.iterate {H} {F} (fun R => 1 ≤ R.{sm} ∧ 1 ≤ R.{bg})",
                 f"    (fun R hg => {base}_unit R hg.1 hg.2) R.{bg} R (fun k hk => by",
                 f"      rw [{F}_iter]; exact ⟨by show 1 ≤ R.{sm} - k; omega, by show 1 ≤ R.{bg} - k; omega⟩)",
                 f"  rw [{F}_iter, Nat.sub_self] at hit"]
        first_ptr = P(prefix[0][1]) if prefix else P(bigdec)
        if pos:
            lines.append(f"  have h1 : RAtPos {H} {r0} {first_ptr} {r1} :=")
            lines.append(f"    fun z hz => ⟨_, by gap, Nodes.{b['head']}_pos _ z (by show 1 ≤ R.{sm} - R.{bg}; omega) (by gap)⟩")
        else:
            lines.append(f"  have h1 : RAt {H} {r0} {first_ptr} {r1} :=")
            lines.append(f"    fun z hz => ⟨_, by gap, (Nodes.{b['head']}_pos _ z (by show 1 ≤ R.{sm} - R.{bg}; omega) (by gap)).toAReaches⟩")
        k = 2
        cur_s = f"R.s + R.{bg}"
        for i, (kk, node, reg) in enumerate(prefix):
            nxt = P(prefix[i + 1][1]) if i + 1 < len(prefix) else P(bigdec)
            before = rec(b, f"R.{sm} - R.{bg} - 1", cur_s, "0", acc_f)
            if kk == "inc":
                assert reg == "s", (node, reg)
                cur_s = f"{cur_s} + 1"
                lines.append(f"  have h{k} : RAt _ {before} {nxt} {rec(b, f'R.{sm} - R.{bg} - 1', cur_s, '0', acc_f)} :=")
                lines.append(f"    fun z hz => ⟨_, by gap, (Nodes.{node} _ z (by gap)).toAReaches⟩")
            else:
                lines.append(f"  have h{k} := node_rat (R := {before}) (P' := {nxt}) (fun z hz => Nodes.{node} _ z (by gap)) (fun z hz => by gap)")
            k += 1
        # big.decnz fails
        nxt = P(under[0][1])
        lines.append(f"  have h{k} : RAt _ {r2} {nxt} {r2} :=")
        lines.append(f"    fun z hz => ⟨_, by gap, (Nodes.{bigdec}_zero _ z rfl (by gap)).toAReaches⟩")
        k += 1
        cur_rec_u = r2
        for i, item in enumerate(under):
            nxt = P(under[i + 1][1]) if i + 1 < len(under) else T
            if item[0] == "loop":
                lines.append(f"  have h{k} := {item[1]}_loop {cur_rec_u}")
                cur_rec_u = rec(b, f"R.{sm} - R.{bg} - 1 + 1 * (R.s + R.{bg} + 1)" if restore else f"R.{sm} - R.{bg} - 1", "0", "0", acc_f)
            else:
                lines.append(f"  have h{k} := node_rat (R := {cur_rec_u}) (P' := {nxt}) (fun z hz => Nodes.{item[1]} _ z (by gap)) (fun z hz => by gap)")
            k += 1
        if pos:
            rest = "h2"
            for j in range(3, k):
                rest = f"({rest}.trans h{j})"
            chain = f"RAtPos.trans_left hit (RAtPos.trans_right h1 {rest})"
        else:
            chain = "hit"
            for j in range(1, k):
                chain = f"({chain}.trans h{j})"
        if restore:
            lines.append(f"  refine ({chain}).cast' ?_")
            lines.append(f"  simp only [{RECORD}.mk.injEq, true_and, and_true]")
            lines.append(f"  omega")
        else:
            lines.append(f"  exact {chain}")
        out.append("\n".join(lines))

hdr = f'''import {NS}.Segments{SUFFIX}

/-!
# The flag-free subtraction loops of the {SUFFIX}-state {C['problem']} machine -- GENERATED

{spec["doc"]}

Generated by `tools/gen_hand.py`; do not edit by hand.
-/

namespace {FNS}

open Multi Multi.Framework

theorem RAt.cast' {{P R P' R' R''}} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h

theorem node_rat {{P P' : List (Fin 2)}} {{R R' : {RECORD}}} {{zf : ℕ → ℕ}}
    (h : ∀ z, P.length + z ≥ 51 → AReachesPos ⟨P, z, R.toList, NREG⟩ ⟨P', zf z, R'.toList, NREG⟩)
    (hz : ∀ z, P.length + z ≥ 51 → P'.length + zf z ≥ 51) : RAt P R P' R' :=
  fun z hz' => ⟨zf z, hz z hz', (h z hz').toAReaches⟩

''' + "\n".join(f"abbrev {a} : List (Fin 2) := {p}" for a, p in abbrevs.items()) + "\n\n"
open(f"{LEAN_DIR}/Hand{SUFFIX}.lean", "w", encoding="utf-8").write(hdr + "\n\n".join(out) + f"\n\nend {FNS}\n")
print("written", f"{LEAN_DIR}/Hand{SUFFIX}.lean", len(out), "lemmas")
