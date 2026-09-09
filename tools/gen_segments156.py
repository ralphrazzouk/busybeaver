"""Generate lean/BBLadder/Markov/Segments156.lean: register-level lemmas for the *non-simple* parts of the compiled Markov program, from cfg156.json / zouts156.json / the simple loops.

  * `sub_flag` inner loops (`while s ≠ 0: small += 1; if big ≠ 0 then big -= 1 else f += 1`): one iteration in each of its two branches, then the iterated closed form.
  * Straight-line segments between "program points": a path of inc / cont / brk nodes and simple-loop heads, composed into one `RAt` with the total register effect.

Everything is emitted as `RAt` on `{RECORD}`; the gap is threaded explicitly through the node lemmas' output expressions so that every side condition is a closed `omega` goal.
"""
import json, sys, collections, os
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbcfg import C, FIELD as _REG, RECORD, NS, FNS, SUFFIX, LEAN_DIR, JSON
cfg = json.load(open(JSON("cfg")))
nodes, lab = cfg["nodes"], cfg["labels"]
ZOUT = json.load(open(JSON("zouts")))
REG = _REG
FIELDS = ["z", "d0", "d", "c", "e0", "g", "e", "hr", "f", "s"]
bylab = {v: k for k, v in lab.items()}


def L(bits):
    return "[" + ", ".join(bits) + "]"


def zsub(expr, zterm):
    return "(" + expr.replace("z", f"({zterm})", 1) + ")" if expr.startswith("z") else expr


class Eff:
    """A register effect as a dict field -> (add, sub) of ℕ literals or symbolic terms."""
    def __init__(self):
        self.d = {}   # field -> list of ('+', k) / ('-', k) / ('set', term)

    def inc(self, f, k=1): self.d.setdefault(f, []).append(("+", k)); return self
    def dec(self, f, k=1): self.d.setdefault(f, []).append(("-", k)); return self

    def lean(self, base="R"):
        parts = []
        for f, ops in self.d.items():
            t = f"{base}.{f}"
            for op, k in ops:
                t = f"{t} {op} {k}"
            parts.append(f"{f} := {t}")
        return "{" + base + " with " + ", ".join(parts) + "}" if parts else base


def chain_lemma(name, doc, start, path, hyps, extra_hyps=""):
    """path: list of (node_label, branch) with branch in None|'pos'|'zero'; hyps: list of
    (node_label, hypname) giving the register hypothesis each dec node uses. Returns the Lean
    text and the final effect record (as a string) and end pointer."""
    cur_R = "R"; cur_z = "z"; apps = []
    hy = dict(hyps)
    for q, br in path:
        n = nodes[bylab[q]]
        if n["kind"] == "dec":
            fld = REG[n["reg"]]
            h = hy[q]
            if br == "pos":
                apps.append(f"(Nodes.{q}_pos {cur_R} ({cur_z}) {h} (by gap)).toAReaches")
                cur_R = f"{{{cur_R} with {fld} := {cur_R}.{fld} - 1}}"
                cur_z = zsub(ZOUT[q + "_pos"], cur_z)
            else:
                apps.append(f"(Nodes.{q}_zero {cur_R} ({cur_z}) {h} (by gap)).toAReaches")
                cur_z = zsub(ZOUT[q + "_zero"], cur_z)
        elif n["kind"] == "inc":
            fld = REG[n["reg"]]
            apps.append(f"(Nodes.{q} {cur_R} ({cur_z}) (by gap)).toAReaches")
            cur_R = f"{{{cur_R} with {fld} := {cur_R}.{fld} + 1}}"
            cur_z = zsub(ZOUT[q], cur_z)
        else:
            apps.append(f"(Nodes.{q} {cur_R} ({cur_z}) (by gap)).toAReaches")
            cur_z = zsub(ZOUT[q], cur_z)
    term = "AReaches.refl _"
    for a in reversed(apps):
        term = f"{a}.trans ({term})"
    end_node = path[-1][0]; n = nodes[bylab[end_node]]
    end_ptr = n["succ"]["next"] if n["kind"] != "dec" else n["succ"][path[-1][1]]
    return term, end_ptr


out = []

# ------------------------------------------------------------------ sub_flag inner loops
# detect sub_flag inner loops from the graph:
#   head: dec s  --pos--> incn: inc small --> test: dec big --pos--> brk: brk1 --> back: cont1 --> head
#                                                          \--zero--> flag: inc f --> back
def detect_subflags():
    found = []
    for P, n in nodes.items():
        if n["kind"] != "dec" or REG[n["reg"]] != "s":
            continue
        incn = nodes[n["succ"]["pos"]]
        if incn["kind"] != "inc": continue
        test = nodes[incn["succ"]["next"]]
        if test["kind"] != "dec": continue
        brk = nodes[test["succ"]["pos"]]; flag = nodes[test["succ"]["zero"]]
        if brk["kind"] != "brk1" or flag["kind"] != "inc": continue
        back = nodes[brk["succ"]["next"]]
        if back["kind"] != "cont1" or flag["succ"]["next"] != brk["succ"]["next"] or back["succ"]["next"] != P:
            continue
        found.append((lab[P], lab[n["succ"]["pos"]], lab[incn["succ"]["next"]], lab[test["succ"]["pos"]],
                      lab[test["succ"]["zero"]], lab[brk["succ"]["next"]], REG[incn["reg"]], REG[test["reg"]],
                      REG[flag["reg"]]))
    return found

SUBFLAGS = detect_subflags()
print("sub_flag loops:", [(h, small, big, fl) for h, _, _, _, _, _, small, big, fl in SUBFLAGS])
for head, incn, test, brk, flag, back, small, big, flg in SUBFLAGS:
    P = bylab[head]
    # branch big ≠ 0
    term, endp = chain_lemma("", "", P, [(head, "pos"), (incn, None), (test, "pos"), (brk, None), (back, None)],
                             [(head, "hs"), (test, "hb")])
    assert endp == P, (head, endp)
    eff_pos = f"{{R with s := R.s - 1, {small} := R.{small} + 1, {big} := R.{big} - 1}}"
    out.append(f'''/-- `{head}` (`{big} ≠ 0`): one iteration of the `sub_flag` loop, `{big} -= 1`. -/
theorem {head}_body_pos (R : {RECORD}) (hs : 1 ≤ R.s) (hb : 1 ≤ R.{big}) :
    RAt {L(P)} R {L(P)} {eff_pos} := by
  intro z hz
  have hc := {term}
  exact ⟨_, by gap, hc⟩
''')
    term, endp = chain_lemma("", "", P, [(head, "pos"), (incn, None), (test, "zero"), (flag, None), (back, None)],
                             [(head, "hs"), (test, "hb")])
    assert endp == P, (head, endp)
    eff_zero = f"{{R with s := R.s - 1, {small} := R.{small} + 1, {flg} := R.{flg} + 1}}"
    out.append(f'''/-- `{head}` (`{big} = 0`): one iteration of the `sub_flag` loop, the flag is raised. -/
theorem {head}_body_zero (R : {RECORD}) (hs : 1 ≤ R.s) (hb : R.{big} = 0) :
    RAt {L(P)} R {L(P)} {eff_zero} := by
  intro z hz
  have hc := {term}
  exact ⟨_, by gap, hc⟩
''')
    # the whole loop: s iterations; big ↦ big − s, f ↦ f + (s − big), small ↦ small + s
    exitp = nodes[P]["succ"]["zero"]
    out.append(f'''/-- `{head}`: the whole `sub_flag` loop. `{small}` is restored by `s`, `{big}` loses `min(s, {big})`,
and the flag `{flg}` gains `s − {big}` (truncated). -/
theorem {head}_loop (R : {RECORD}) :
    RAt {L(P)} R {L(exitp)}
      {{R with s := 0, {small} := R.{small} + R.s, {big} := R.{big} - R.s, {flg} := R.{flg} + (R.s - R.{big})}} := by
  -- induction on `s`, generalising the other registers
  suffices h : ∀ (n : ℕ) (R : {RECORD}), R.s = n →
      RAt {L(P)} R {L(P)}
        {{R with s := 0, {small} := R.{small} + n, {big} := R.{big} - n, {flg} := R.{flg} + (n - R.{big})}} by
    refine (h R.s R rfl).trans ?_
    intro z hz
    have hc := (Nodes.{head}_zero
      {{R with s := 0, {small} := R.{small} + R.s, {big} := R.{big} - R.s, {flg} := R.{flg} + (R.s - R.{big})}} z rfl (by gap)).toAReaches
    exact ⟨_, by gap, hc⟩
  intro n
  induction n with
  | zero =>
    intro R hR
    have : R = {{R with s := 0, {small} := R.{small} + 0, {big} := R.{big} - 0, {flg} := R.{flg} + (0 - R.{big})}} := by
      cases R; simp at hR ⊢; exact hR
    rw [← this]
    exact RAt.refl _ _
  | succ n ih =>
    intro R hR
    by_cases hb : 1 ≤ R.{big}
    · refine ({head}_body_pos R (by omega) hb).trans ?_
      have := ih {eff_pos} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{{eff_pos} with s := 0, {small} := {eff_pos}.{small} + n, {big} := {eff_pos}.{big} - n, {flg} := {eff_pos}.{flg} + (n - {eff_pos}.{big})}} : {RECORD})
          = {{R with s := 0, {small} := R.{small} + (n + 1), {big} := R.{big} - (n + 1), {flg} := R.{flg} + (n + 1 - R.{big})}} := by
        simp only [{RECORD}.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _
    · have hb0 : R.{big} = 0 := by omega
      refine ({head}_body_zero R (by omega) hb0).trans ?_
      have := ih {eff_zero} (by simp; omega)
      refine this.trans ?_
      intro z hz
      refine ⟨z, hz, ?_⟩
      have e : ({{{eff_zero} with s := 0, {small} := {eff_zero}.{small} + n, {big} := {eff_zero}.{big} - n, {flg} := {eff_zero}.{flg} + (n - {eff_zero}.{big})}} : {RECORD})
          = {{R with s := 0, {small} := R.{small} + (n + 1), {big} := R.{big} - (n + 1), {flg} := R.{flg} + (n + 1 - R.{big})}} := by
        simp only [{RECORD}.mk.injEq, true_and, and_true]; omega
      rw [e]
      exact AReaches.refl _
''')

hdr = f'''import {NS}.Loops{SUFFIX}

/-!
# The `sub_flag` loops and the straight-line segments -- GENERATED

`tools/gen_segments156.py`.
-/

namespace {FNS}

open Multi Multi.Framework

'''
open(f"{LEAN_DIR}/Segments{SUFFIX}.lean", "w", encoding="utf-8").write(hdr + "\n".join(out) + f"\nend {FNS}\n")
print("written")
