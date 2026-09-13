"""Generate lean/BBRank/Markov/Steps156.lean: each `Program2.step` as a register-level run of the 156-state machine, composed from the generated node / loop / sub_flag lemmas.

Machine program points (CFG labels) and the Program2 locations they represent:
    N1   round_body start (loop head of zero(c))         roundStart
    N45  x_body start (loop head of copy_add(d,g))       xTop
    N61  y-loop test (while_decnz g)                     yTop
    N62  x_step start (loop head of sub_flag(d,c,f))     xNext
    N70  halt                                            halted

Register correspondence (machine R : {RECORD} against Program2 registers r), measured on the run:
    roundStart:  R.z + 1 = r.z,  R.d0 + (2 r.z - 4) = r.d0,  R.d = R.g = R.s = R.f = 0
    xTop:        R.z = r.z, R.d0 = r.d0, R.c = r.c, R.d = r.d, R.e0 + 2 = r.e0 + 3 r.z,
                 R.hr + r.h = 2, R.g = R.s = R.f = 0
    yTop:        as xTop but R.e0 + 2 = r.e0, R.g = r.g, R.e = r.e
    xNext:       as yTop with R.g = 0 (the y block always leaves g = 0)
The e0 offset: the machine keeps e0 = 3xz - 2 so that `e := e0 - 1` lands on 3xz - 3 = b - 3.
"""
import json, sys, os
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbcfg import C, FIELD as _REG, RECORD, NS, FNS, SUFFIX, LEAN_DIR, JSON
cfg = json.load(open(JSON("cfg")))
nodes, lab = cfg["nodes"], cfg["labels"]
ZOUT = json.load(open(JSON("zouts")))
REG = _REG
bylab = {v: k for k, v in lab.items()}
import re as _re
LOOPS = set()
for _f in [f"{LEAN_DIR}/Loops{SUFFIX}.lean", f"{LEAN_DIR}/Segments{SUFFIX}.lean"]:
    LOOPS |= set(_re.findall(r"^theorem (N\d+)_loop ", open(_f, encoding="utf-8").read(), _re.M))


def L(bits):
    return "[" + ", ".join(bits) + "]"


out = []
wrapped = set()


def wrap(q, br=None):
    """RAt wrapper for a single node lemma."""
    key = (q, br)
    if key in wrapped:
        return
    wrapped.add(key)
    n = nodes[bylab[q]]
    P = bylab[q]
    if n["kind"] == "dec":
        fld = REG[n["reg"]]
        if br == "pos":
            tgt = f"{L(n['succ']['pos'])} {{R with {fld} := R.{fld} - 1}}"
            out.append("\n".join([
                f"theorem {q}_pos_p (R : {RECORD}) (h : 1 ≤ R.{fld}) : RAtPos {L(P)} R {tgt} :=",
                f"  fun z hz => ⟨_, by gap, Nodes.{q}_pos R z h (by gap)⟩",
                f"theorem {q}_pos_r (R : {RECORD}) (h : 1 ≤ R.{fld}) : RAt {L(P)} R {tgt} := ({q}_pos_p R h).toRAt", ""]))
        else:
            tgt = f"{L(n['succ']['zero'])} R"
            out.append("\n".join([
                f"theorem {q}_zero_p (R : {RECORD}) (h : R.{fld} = 0) : RAtPos {L(P)} R {tgt} :=",
                f"  fun z hz => ⟨_, by gap, Nodes.{q}_zero R z h (by gap)⟩",
                f"theorem {q}_zero_r (R : {RECORD}) (h : R.{fld} = 0) : RAt {L(P)} R {tgt} := ({q}_zero_p R h).toRAt", ""]))
    elif n["kind"] == "inc":
        fld = REG[n["reg"]]
        tgt = f"{L(n['succ']['next'])} {{R with {fld} := R.{fld} + 1}}"
        out.append("\n".join([
            f"theorem {q}_p (R : {RECORD}) : RAtPos {L(P)} R {tgt} :=",
            f"  fun z hz => ⟨_, by gap, Nodes.{q} R z (by gap)⟩",
            f"theorem {q}_r (R : {RECORD}) : RAt {L(P)} R {tgt} := ({q}_p R).toRAt", ""]))
    else:
        tgt = f"{L(n['succ']['next'])} R"
        out.append("\n".join([
            f"theorem {q}_p (R : {RECORD}) : RAtPos {L(P)} R {tgt} :=",
            f"  fun z hz => ⟨_, by gap, Nodes.{q} R z (by gap)⟩",
            f"theorem {q}_r (R : {RECORD}) : RAt {L(P)} R {tgt} := ({q}_p R).toRAt", ""]))


HAND_ALIASES = {"MUL": "mul_loop", "SUBC": "sub_complete", "SUBU": "sub_underflow"}
HAND_TERMS = set()   # emitted terms that are hand lemmas or loops (not single-node lemmas)
POS_TERMS = set()    # hand lemmas that are already `RAtPos` ('HP:name')


def path(items):
    """items: 'Nk' (loop or plain node), 'Nk@+' (dec pos), 'Nk@0' (dec zero), or a hand lemma
    'H:name' (also the aliases MUL / SUBC / SUBU) taking `_ (by ...)` for its record and side condition.
    Returns the Lean trans-chain over the RAt lemmas; threading the record is left to Lean."""
    terms = []
    side = "(by first | assumption | (simp; done) | (simp; omega) | omega)"
    for it in items:
        if it.endswith("@+"):
            q = it[:-2]; wrap(q, "pos"); terms.append(f"({q}_pos_r _ {side})")
        elif it.endswith("@0"):
            q = it[:-2]; wrap(q, "zero"); terms.append(f"({q}_zero_r _ {side})")
        elif it.startswith("HP:"):
            t = f"({it[3:]} _ {side})"
            HAND_TERMS.add(t); POS_TERMS.add(t); terms.append(t)
        elif it in HAND_ALIASES or it.startswith("H:"):
            t = f"({HAND_ALIASES.get(it, it[2:])} _ {side})"
            HAND_TERMS.add(t); terms.append(t)
        elif it in LOOPS:
            t = f"({it}_loop _)"
            HAND_TERMS.add(t); terms.append(t)
        else:
            wrap(it); terms.append(f"({it}_r _)")
    return terms


# ---- the program steps as machine paths, per problem
STEPS_BY_PROBLEM = {
 "markov": [
    ("round", "N1", "N45",
     ["N1", "N3", "N5", "N8", "N11", "N15@+", "N18@+", "N19", "N24", "N26", "N27", "N29", "N32", "N35", "N38", "N41", "N43"],
     "(h15 : 1 ≤ R.d0 + 2 * R.z) (h18 : 1 ≤ R.d0 + 2 * R.z - 1)",
     "{R with z := R.z + 1, c := 3 * R.z, d0 := R.d0 + 2 * R.z - 2, hr := 2, d := R.d + (R.d0 + 2 * R.z - 2), e0 := 3 * R.z + 1, s := 0}",
     "`round_body` up to the x-loop: the round bookkeeping."),
    ("xtop", "N45", "N61", ["N45", "N47", "N50", "N53", "N56", "N59@+"], "(h59 : 1 ≤ R.e0)",
     "{R with g := R.g + R.d, e := R.e0 - 1, s := 0}", "`x_body` up to the y block: `g := d`, `e := e0 − 1`."),
    ("y_sub", "N61", "N61", ["N61@+", "N64", "N68", "N75", "N81@0", "N90@+", "N99@+", "N100"],
     "(hg : 1 ≤ R.g) (hge : R.e ≤ R.g) (he : 2 ≤ R.e) (hf : R.f = 0)",
     "{R with g := R.g - R.e, e := R.e - 2, s := 0}", "one y iteration with `g ≥ e`: `g −= e; e −= 2`."),
    ("y_break", "N61", "N62", ["N61@+", "N64", "N68", "N75", "N81@+", "N89", "N98"],
     "(hg : 1 ≤ R.g) (hlt : R.g < R.e) (hf : R.f = 0)", "{R with g := 0, s := 0, f := 0}",
     "one y iteration with `g < e`: the y block is left."),
    ("y_hit", "N61", "N62", ["N61@0", "N65@+", "N69"], "(hg : R.g = 0) (hhr : 1 ≤ R.hr)",
     "{R with hr := R.hr - 1}", "a hit with budget left: `hr −= 1`."),
    ("x_cont", "N62", "N45", ["N62", "N67", "N73@0", "N78@+", "N86@+", "N87", "N94", "N92"],
     "(hdc : R.c ≤ R.d) (hc2 : 2 ≤ R.c) (hf : R.f = 0)",
     "{R with d := R.d - R.c, c := R.c - 2, e0 := R.e0 + 3 * R.z, s := 0}",
     "`x_step` with `d ≥ c`: `d −= c; c −= 2; e0 += 3z`, back to the x-loop top."),
    ("x_end", "N62", "N1", ["N62", "N67", "N73@+", "N77", "N85", "N22"], "(hdc : R.d < R.c) (hf : R.f = 0)",
     "{R with d := 0, f := 0, s := 0}", "`x_step` with `d < c`: the round ends."),
 ],
 "markov140": [
    ("round", "N1", "N24",
     ["N1", "N3", "N4", "N5", "N7", "N9", "N11", "N14@+", "N16@+", "N17", "N21"],
     "(h14 : 1 ≤ R.d0 + 2 * R.z) (h16 : 1 ≤ R.d0 + 2 * R.z - 1)",
     "{R with hr := 2, c := 3 * R.z, e0 := 3 * R.z, d0 := 0, d := R.d + (R.d0 + 2 * R.z - 2), z := R.z + 1, s := 0}",
     "`round_body` up to the x-loop: `hr := 2`, `c := e0 := 3z`, `d := d0 + 2z − 2` (moved), `z += 1`."),
    ("xtop", "N24", "N41", ["N24", "N27", "N31", "N34", "N38@+"], "(h38 : 1 ≤ R.e0)",
     "{R with g := R.g + R.d, d := 0, e := R.e0 - 1, s := 0}", "`x_body` up to the y block: `g := d` (moved), `e := e0 − 1`."),
    ("y_sub", "N41", "N41", ["N41@+", "N45", "H:ystep_complete", "N49@0", "N56", "N64@+", "N74@+", "N75"],
     "(hg : 1 ≤ R.g) (hge : R.e ≤ R.g - 1) (he : 2 ≤ R.e)",
     "{R with g := R.g - 1 - R.e, d := R.d + 1 + R.e, e := R.e - 2, s := 0}", "one y iteration with `g ≥ e + 1`: `g −= e + 1; d += e + 1; e −= 2`."),
    ("y_break", "N41", "N42", ["N41@+", "N45", "H:ystep_underflow"], "(hg : 1 ≤ R.g) (hlt : R.g - 1 < R.e)",
     "{R with g := 0, d := R.d + R.g, e := R.e - R.g, s := 0}", "one y iteration with `g < e + 1`: the y block is left, `d` rebuilt."),
    ("y_hit", "N41", "N42", ["N41@0", "N46@+", "N50"], "(hg : R.g = 0) (hhr : 1 ≤ R.hr)",
     "{R with hr := R.hr - 1}", "a hit with budget left: `hr −= 1`."),
    ("x_cont", "N42", "N24", ["H:xstep_complete", "N42@0", "N48", "N54@+", "N60@+", "N61", "N70", "N68"],
     "(hcd : R.c ≤ R.d) (hc2 : 2 ≤ R.c)",
     "{R with d := R.d - R.c, d0 := R.d0 + R.c, c := R.c - 2, e0 := R.e0 + 3 * R.z, s := 0}",
     "`x_step` with `d ≥ c`: `d −= c` (into `d0`); `c −= 2; e0 += 3z`, back to the x-loop top."),
    ("x_end", "N42", "N1", ["HP:xstep_underflow_pos"], "(hdc : R.d < R.c)",
     "{R with d := 0, d0 := R.d0 + R.d, c := R.c - R.d - 1, s := 0}", "`x_step` with `d < c`: the round ends, `d` moved into `d0`."),
 ],
 "legendre": [
    ("round", "N1", "N12", ["N1", "N3", "N5", "N8", "N10"], "",
     "{R with cnt := 2 * R.n + 2, s := 0}", "`round_body` opening: `cnt := 2n + 2`."),
    ("cand_end", "N12", "N15", ["N12@0"], "(hc : R.cnt = 0)", "R", "`while cnt` exits: to the verdict."),
    ("cand_next", "N12", "N39", ["N12@+", "N14", "N16", "N20", "N23", "N25", "N28", "N31", "N34@+", "N36@+"],
     "(hc : 1 ≤ R.cnt) (hp : 1 ≤ R.p)",
     "{R with cnt := R.cnt - 1, p := R.p + 1, d := 2, c := R.p + 1 - 2, s := 0}",
     "next candidate: `cnt −= 1; p += 1; d := 2; c := p − 2`."),
    ("div_prime", "N39", "N12", ["N39@0", "N42", "N40", "N37"], "(hc : R.c = 0)",
     "{R with fnd := R.fnd + 1, d := R.d + 1}", "no divisor left: `p` is prime, `fnd += 1`."),
    ("div_next", "N39", "N49", ["N39@+", "N41", "N44", "N46"], "(hc : 1 ≤ R.c)",
     "{R with c := R.c - 1, r := R.p, s := 0}", "try the next divisor: `c −= 1; r := p`."),
    ("mod_zero", "N49", "N12", ["N49@0", "N52", "N56", "N40", "N37"], "(hr : R.r = 0)",
     "{R with c := 0, d := R.d + 1}", "`r = 0`: `d ∣ p`, composite; leave the divisor loop."),
    ("mod_sub", "N49", "N49", ["N49@+", "N51", "N54", "N58", "N61@0", "N64", "N69@+", "N72"],
     "(hr : 1 ≤ R.r) (hrd : R.d ≤ R.r) (hfl : R.fl = 0)",
     "{R with r := R.r - R.d, s := 0}", "`r ≥ d`: `r −= d`."),
    ("mod_lt", "N49", "N39", ["N49@+", "N51", "N54", "N58", "N61@+", "N63", "N68", "N71", "N73"],
     "(hr : 1 ≤ R.r) (hrd : R.r < R.d) (hfl : R.fl = 0)",
     "{R with r := 0, d := R.d + 1, fl := 0, s := 0}", "`0 < r < d`: `d ∤ p`; `d += 1`."),
    ("verdict_go", "N15", "N1", ["N15@+", "N17", "N22", "N24", "N26", "N29"], "(hf : 1 ≤ R.fnd)",
     "{R with fnd := 0, p := R.p + 1, n := R.n + 1}", "primes were found: next round."),
 ],
 "oddperfect": [
    ("round", "N1", "N15", ["N1", "N3", "N5", "N6", "N8", "N10", "N13@+"], "(hn : 1 ≤ R.n)",
     "{R with sm := 0, d := 1, c := R.n - 1, s := 0}", "`round_body` opening: `sm := 0; d := 1; c := n − 1`."),
    ("div_end", "N15", "N19", ["N15@0"], "(hc : R.c = 0)", "R", "`while c` exits: to the final test."),
    ("div_next", "N15", "N31", ["N15@+", "N18", "N21", "N25"], "(hc : 1 ≤ R.c)",
     "{R with c := R.c - 1, r := R.n, s := 0}", "next divisor: `c −= 1; r := n`."),
    ("mod_zero", "N31", "N15", ["N31@0", "N37", "N47", "N56", "N62"], "(hr : R.r = 0)",
     "{R with sm := R.sm + R.d, d := R.d + 1, s := 0}", "`r = 0`: `d ∣ n`, `sm += d; d += 1`."),
    ("mod_sub", "N31", "N31", ["N31@+", "N36", "N45", "N53", "N60@0", "N65", "N71@+", "N73"],
     "(hr : 1 ≤ R.r) (hrd : R.d ≤ R.r) (hfl : R.fl = 0)",
     "{R with r := R.r - R.d, s := 0}", "`r ≥ d`: `r −= d`."),
    ("mod_lt", "N31", "N15", ["N31@+", "N36", "N45", "N53", "N60@+", "N64", "N70", "N56", "N62"],
     "(hr : 1 ≤ R.r) (hrd : R.r < R.d) (hfl : R.fl = 0)",
     "{R with r := 0, d := R.d + 1, fl := 0, s := 0}", "`0 < r < d`: `d ∤ n`; `d += 1`."),
    ("final_lt", "N19", "N1", ["N19", "N23", "N28@+", "N33", "N41", "N49", "N57", "N16"],
     "(hlt : R.sm < R.n) (hfl : R.fl = 0)",
     "{R with sm := 0, fl := 0, n := R.n + 2, s := 0}", "`sm < n`: not perfect; next odd `n`."),
    ("final_gt", "N19", "N1", ["N19", "N23", "N28@0", "N34@+", "N42", "N51", "N49", "N57", "N16"],
     "(hgt : R.n < R.sm) (hfl : R.fl = 0)",
     "{R with sm := 0, fl := 0, n := R.n + 2, s := 0}", "`sm > n`: not perfect; next odd `n`."),
 ],
 "oddperfect116": [
    ("round", "N1", "N11", ["N1", "N3", "N4", "N6", "N9@+"], "(hn : 1 ≤ R.n)",
     "{R with d := 1, c := R.c + R.n - 1, s := 0}", "`round_body` opening without the `sm`/`c` resets: `d := 1; c += n − 1`."),
    ("div_end", "N11", "N15", ["N11@0"], "(hc : R.c = 0)", "R", "`while c` exits: to the final test."),
    ("div_next", "N11", "N22", ["N11@+", "N14", "N17"], "(hc : 1 ≤ R.c)",
     "{R with c := R.c - 1, r := R.r + R.n, s := 0}", "next divisor without the `r` reset: `c −= 1; r += n`."),
    ("mod_zero", "N22", "N11", ["N22@0", "N28", "N35", "N46", "N55"], "(hr : R.r = 0)",
     "{R with sm := R.sm + R.d, d := R.d + 1, s := 0}", "`r = 0`: `d ∣ n`, `sm += d; d += 1`."),
    ("mod_sub", "N22", "N22", ["N22@+", "N27", "N33", "N43", "N53@0", "N59", "N65@+", "N67"],
     "(hr : 1 ≤ R.r) (hrd : R.d ≤ R.r) (hfl : R.fl = 0)",
     "{R with r := R.r - R.d, s := 0}", "`r ≥ d`: `r −= d`."),
    ("mod_lt", "N22", "N11", ["N22@+", "N27", "N33", "N43", "N53@+", "N58", "N64", "N46", "N55"],
     "(hr : 1 ≤ R.r) (hrd : R.r < R.d) (hfl : R.fl = 0)",
     "{R with r := 0, d := R.d + 1, fl := 0, s := 0}", "`0 < r < d`: `d ∤ n`; `d += 1`."),
    ("final_lt", "N15", "N1", ["N15", "N19", "N25@+", "N30", "N39", "N48", "N56", "N12"],
     "(hlt : R.sm < R.n) (hfl : R.fl = 0)",
     "{R with sm := 0, fl := 0, n := R.n + 2, s := 0}", "`sm < n`: not perfect; next odd `n`."),
    ("final_gt", "N15", "N1", ["N15", "N19", "N25@0", "N31@+", "N40", "N50", "N48", "N56", "N12"],
     "(hgt : R.n < R.sm) (hfl : R.fl = 0)",
     "{R with sm := 0, fl := 0, n := R.n + 2, s := 0}", "`sm > n`: not perfect; next odd `n`."),
 ],
 "brocard98": [
    ("round", "N5", "N12", ["N5", "N7", "N10"], "",
     "{R with r := R.r + R.f + 1, s := 0}", "`roundStart`: `r := f + 1` (`r` is `0` here; `w` is `0` after the product)."),
    ("test_hit_go", "N12", "N24", ["N12@0", "N15@+", "N18"], "(hr : R.r = 0) (hh : 1 ≤ R.h)",
     "{R with h := R.h - 1}", "`test` with `r = 0` and `h > 0`: a known solution, `h −= 1`, advance."),
    ("test_sub", "N12", "N12", ["N12@+", "SUBC", "N14@0", "N17", "N23", "N29", "N33"],
     "(hr : 1 ≤ R.r) (hrw : R.w ≤ R.r - 1)",
     "{R with r := R.r - 1 - R.w, w := R.w + 2, s := 0}", "`test` with `r − 1 ≥ w`: `r −= 1 + w; w += 2`."),
    ("test_underflow", "N12", "N24", ["N12@+", "SUBU"], "(hr : 1 ≤ R.r) (hrw : R.r - 1 < R.w)",
     "{R with r := 0, w := R.w + R.s - 1, s := 0}", "`test` with `r − 1 < w`: not a square, advance."),
    ("advance", "N24", "N5", ["N24", "N30", "N35", "MUL"], "",
     "{R with n := R.n + 1, f := R.f * (R.n + 1), w := 0, s := 0}", "`advance`: `n += 1; w := 0; f *= n` (with `w` as the scratch)."),
 ],
 "weak_collatz101": [
    ("round", "N2", "N10", ["N2", "N3", "N5", "N7"], "(hck : R.ck = 0)",
     "{R with n := R.n + 1, v := R.n + 1, ck := R.n + 1, s := 0}", "`roundStart`: `n += 1; v := n; ck := n`."),
    ("loop_end", "N10", "N2", ["N10@0", "N13"], "(hck : R.ck = 0)", "R", "`loopTop` with `ck = 0`: the next round."),
    ("loop_gt", "N10", "N10", ["N10@+", "H:halve_run", "N21", "H:cmp_complete", "N27@0", "N32@+", "N36", "N41", "N45", "N43", "N48"],
     "(hck : 1 ≤ R.ck) (ht : R.t = 0) (hgt : R.n < T R.v)",
     "{R with ck := R.ck - 1, v := T R.v, t := 0, s := 0}", "`loopTop` with `T v > n`: `ck −= 1; v := T v`, no hit."),
    ("loop_lt", "N10", "N10", ["N10@+", "H:halve_run", "N21", "H:cmp_underflow"],
     "(hck : 1 ≤ R.ck) (ht : R.t = 0) (hlt : T R.v < R.n)",
     "{R with ck := R.ck - 1, v := T R.v, t := 0, s := 0}", "`loopTop` with `T v < n`: `ck −= 1; v := T v`, no hit."),
 ],
 "legendre97": [
    ("round", "N0", "N10", ["N0", "N2", "N5", "N8", "N9"], "NOHS",
     "{R with t := R.t + R.cnt + 1, cnt := R.w + R.cnt + 2, w := 0}", "`roundStart` (the round's tail): skip the untested candidates, `cnt := w + 2`, `t += 1`."),
    ("cand_next", "N10", "N17", ["N10@+", "N11", "N13", "N15"], "NOHS (hc : 1 ≤ R.cnt)",
     "{R with cnt := R.cnt - 1, w := R.w + 1, r := R.r + R.t + 1, d := R.d + R.t, t := 0}", "`candTop` with `cnt > 0`: `P := t + 1` into `r`, `d := t`."),
    ("div_prime", "N17", "N0", ["N17@0", "N20", "N23"], "NOHS (hd : R.d = 0)", "R", "`divTop` with `d = 0`: `P` is prime, leave the candidate loop."),
    ("div_next", "N17", "N22", ["N17@+", "N19"], "NOHS (hd : 1 ≤ R.d)",
     "{R with d := R.d - 1, r := R.r + R.t, t := 0}", "`divTop` with `d > 0`: test `D = d`; `r := t + r`."),
    ("mod_exact_comp", "N22", "N10", ["N22@0", "N26@+", "N28", "N33", "N39"], "NOHS (hr : R.r = 0) (hs : 1 ≤ R.s)",
     "{R with s := 0}", "`modTop` with `r = 0`, `s > 0`: a proper divisor, composite; next candidate."),
    ("mod_exact_prime", "N22", "N17", ["N22@0", "N26@0", "N29", "N35"], "NOHS (hr : R.r = 0) (hs : R.s = 0)",
     "R", "`modTop` with `r = 0 = s`: `D = 1`; back to the divisor loop head (which falls out)."),
    ("mod_sub", "N22", "N22", ["N22@+", "N25", "N27", "H:step_complete", "N31@0", "N38"],
     "NOHS (hr : 1 ≤ R.r) (hle : R.d + R.s ≤ R.r - 1)",
     "{R with r := R.r - 1 - (R.d + R.s), t := R.t + 1 + (R.d + R.s), s := R.d + R.s, d := 0}", "`modTop` with `r − 1 ≥ d + s`: one subtraction of `D`."),
    ("mod_under", "N22", "N17", ["N22@+", "N25", "N27", "H:step_underflow"], "NOHS (hr : 1 ≤ R.r) (hlt : R.r - 1 < R.d + R.s)",
     "{R with r := 0, d := R.d + R.s, s := 0, t := R.t + R.r}", "`modTop` with `r − 1 < d + s`: `D ∤ P`; restore `d`, `t = P`."),
 ],
 "oddperfect96": [
    ("div_end", "N1", "N3", ["N1@0"], "(hd : R.d = 0)", "R", "`divTop` with `d = 0`: to the final comparison."),
    ("div_next", "N1", "N10", ["N1@+", "N2", "N5"], "(hd : 1 ≤ R.d)",
     "{R with d := R.d - 1, r := R.r + R.n, s := 0}", "`divTop` with `d > 0`: `d −= 1; r += n`."),
    ("mod_exact", "N10", "N1", ["N10@0", "N16", "N24", "N31", "N37"], "NOHS (hr : R.r = 0)",
     "{R with d := R.d + R.s, sm := R.sm + R.s + 1, s := 0}", "`modTop` with `r = 0`: `D ∣ n`; `d := d + s`, `sm += s + 1`."),
    ("mod_sub", "N10", "N10", ["N10@+", "N15", "H:step_complete", "N22@0", "N29"],
     "NOHS (hr : 1 ≤ R.r) (hle : R.d + R.s ≤ R.r - 1)",
     "{R with r := R.r - 1 - (R.d + R.s), d := 0, s := R.d + R.s}", "`modTop` with `r − 1 ≥ d + s`: one subtraction of `D`."),
    ("mod_under", "N10", "N1", ["N10@+", "N15", "H:step_underflow"], "NOHS (hr : 1 ≤ R.r) (hlt : R.r - 1 < R.d + R.s)",
     "{R with r := 0, d := R.d + R.s, s := 0}", "`modTop` with `r − 1 < d + s`: `D ∤ n`; restore `d`."),
    ("final_gt", "N3", "N1", ["H:fin_complete", "N3@0", "N7@+", "N12", "N19", "N26", "N33", "N39", "N45", "N48"],
     "(hd : R.d = 0) (hlt : R.n < R.sm)",
     "{R with n := R.n + 2, d := R.n + 1, sm := 0, s := 0}", "`final` with `sm > n`: not perfect; `n += 2`, `d := n + 1`."),
    ("final_lt", "N3", "N1", ["H:fin_underflow", "N19", "N26", "N33", "N39", "N45", "N48"], "(hd : R.d = 0) (hlt : R.sm < R.n)",
     "{R with n := R.n + 2, d := R.n + 1, sm := 0, s := 0}", "`final` with `sm < n`: not perfect; `n += 2`, `d := n + 1`."),
 ],
 "brocard": [
    ("round_skip", "N9", "N12", ["N9@+", "N10"], "(hk : 1 ≤ R.k)", "{R with k := R.k - 1}",
     "`roundStart` with `k > 0`: skip the test."),
    ("round_test", "N9", "N36", ["N9@0", "N11", "N14", "N17", "N22", "N27", "N32"], "(hk : R.k = 0)",
     "{R with r := R.f + 1, w := 1, s := 0}", "`roundStart` with `k = 0`: `r := f + 1; w := 1`."),
    ("test_sub", "N36", "N36", ["N36@+", "N38", "N41", "N43", "N46@0", "N49", "N54", "N56"],
     "(hr : 1 ≤ R.r) (hrw : R.w ≤ R.r) (hfl : R.fl = 0)",
     "{R with r := R.r - R.w, w := R.w + 2, s := 0}", "`test` with `r ≥ w`: `r −= w; w += 2`."),
    ("test_break", "N36", "N12", ["N36@+", "N38", "N41", "N43", "N46@+", "N48", "N53"],
     "(hr : 1 ≤ R.r) (hrw : R.r < R.w) (hfl : R.fl = 0)",
     "{R with r := 0, fl := 0, s := 0}", "`test` with `r < w`: not a square, leave."),
    ("advance", "N12", "N9", ["N12", "N15", "MUL", "N25"], "(hs2 : R.s2 = 0)",
     "{R with n := R.n + 1, f := R.f * (R.n + 1), s2 := 0, s := 0}", "`advance`: `n += 1; f *= n`."),
 ],
}
STEPS = STEPS_BY_PROBLEM[os.environ.get("BBPROB", "markov")]
EXTRA_IMPORT = {"markov": "", "brocard": f"import {NS}.Mul{SUFFIX}", "brocard98": f"import {NS}.Mul{SUFFIX}", "oddperfect96": f"import {NS}.Hand{SUFFIX}", "legendre97": f"import {NS}.Hand{SUFFIX}", "markov140": f"import {NS}.Hand{SUFFIX}", "weak_collatz101": f"import {NS}.Halve{SUFFIX}", "legendre": "", "oddperfect": "", "oddperfect116": ""}[os.environ.get("BBPROB", "markov")]
HALT_WRAPS = {"markov": [("N61", "zero"), ("N65", "zero")], "brocard": [("N36", "zero")], "brocard98": [("N12", "zero"), ("N15", "zero")], "legendre97": [
    ("round", "N0", "N10", ["N0", "N2", "N5", "N8", "N9"], "",
     "{R with t := R.t + R.cnt + 1, cnt := R.w + R.cnt + 2, w := 0}", "`roundStart` (the round's tail): skip the untested candidates, `cnt := w + 2`, `t += 1`."),
    ("cand_next", "N10", "N17", ["N10@+", "N11", "N13", "N15"], "(hc : 1 ≤ R.cnt)",
     "{R with cnt := R.cnt - 1, w := R.w + 1, r := R.r + R.t + 1, d := R.d + R.t, t := 0}", "`candTop` with `cnt > 0`: `P := t + 1` into `r`, `d := t`."),
    ("div_prime", "N17", "N0", ["N17@0", "N20", "N23"], "(hd : R.d = 0)", "R", "`divTop` with `d = 0`: `P` is prime, leave the candidate loop."),
    ("div_next", "N17", "N22", ["N17@+", "N19"], "(hd : 1 ≤ R.d)",
     "{R with d := R.d - 1, r := R.r + R.t, t := 0}", "`divTop` with `d > 0`: test `D = d`; `r := t + r`."),
    ("mod_exact_comp", "N22", "N10", ["N22@0", "N26@+", "N28", "N33", "N39"], "(hr : R.r = 0) (hs : 1 ≤ R.s)",
     "{R with s := 0}", "`modTop` with `r = 0`, `s > 0`: a proper divisor, composite; next candidate."),
    ("mod_exact_prime", "N22", "N17", ["N22@0", "N26@0", "N29", "N35"], "(hr : R.r = 0) (hs : R.s = 0)",
     "R", "`modTop` with `r = 0 = s`: `D = 1`; back to the divisor loop head (which falls out)."),
    ("mod_sub", "N22", "N22", ["N22@+", "N25", "N27", "H:step_complete", "N31@0", "N38"],
     "NOHS (hr : 1 ≤ R.r) (hle : R.d + R.s ≤ R.r - 1)",
     "{R with r := R.r - 1 - (R.d + R.s), t := R.t + 1 + (R.d + R.s), s := R.d + R.s, d := 0}", "`modTop` with `r − 1 ≥ d + s`: one subtraction of `D`."),
    ("mod_under", "N22", "N17", ["N22@+", "N25", "N27", "H:step_underflow"], "(hr : 1 ≤ R.r) (hlt : R.r - 1 < R.d + R.s)",
     "{R with r := 0, d := R.d + R.s, s := 0, t := R.t + R.r}", "`modTop` with `r − 1 < d + s`: `D ∤ P`; restore `d`, `t = P`."),
 ],
 "oddperfect96": [("N3", "zero"), ("N7", "zero")], "legendre97": [("N10", "zero")], "markov140": [("N41", "zero"), ("N46", "zero")], "weak_collatz101": [("N27", "zero"), ("N32", "zero")], "legendre": [("N15", "zero")], "oddperfect": [("N28", "zero"), ("N34", "zero")], "oddperfect116": [("N25", "zero"), ("N31", "zero")]}[os.environ.get("BBPROB", "markov")]

for q, br in HALT_WRAPS:
    wrap(q, br)

step_out = []
for name, src, dst, items, hyps, eff, doc in STEPS:
    terms = path(items)
    # positivity: use the last item if it is a single node, else the first (which must be a node)
    def posify(t):
        return t.replace("_pos_r ", "_pos_p ").replace("_zero_r ", "_zero_p ").replace("_r ", "_p ")
    if terms[0] in POS_TERMS:
        chain = terms[0]
        if len(terms) > 1:
            rest = terms[1]
            for t in terms[2:]:
                rest = f"({rest}.trans {t})"
            chain = f"(RAtPos.trans_right {chain} {rest})"
    elif terms[-1] not in HAND_TERMS:
        last_p = posify(terms[-1])
        if len(terms) == 1:
            chain = last_p
        else:
            chain = terms[0]
            for t in terms[1:-1]:
                chain = f"({chain}.trans {t})"
            chain = f"(RAtPos.trans_left {chain} {last_p})"
    else:
        assert terms[0] not in HAND_TERMS, (name, terms[0])
        first_p = posify(terms[0])
        rest = terms[1]
        for t in terms[2:]:
            rest = f"({rest}.trans {t})"
        chain = f"(RAtPos.trans_right {first_p} {rest})"
    P, Q = bylab[src], bylab[dst]
    # `NOHS` marks a step whose scratch register is live (its value is part of the effect)
    hs_hyp = "(hs : R.s = 0) "
    if hyps == "NOHS" or hyps.startswith("NOHS "):
        hs_hyp, hyps = "", hyps[5:]
    step_out.append(f'''/-- {doc} -/
theorem step_{name} (R : {RECORD}) {hs_hyp}{hyps} :
    RAtPos {L(P)} R {L(Q)} {eff} := by
  refine ({chain}).cast ?_
  try simp only [{RECORD}.mk.injEq, true_and, and_true]
  repeat' constructor
  all_goals first | trivial | assumption | omega | (simp only [*]; done) | (simp only [*]; ring1) | ring1 | (cases R; simp_all)
''')

hdr = f'''import {NS}.Segments{SUFFIX}
{EXTRA_IMPORT}

/-!
# The `Program2` steps as machine runs -- GENERATED

`tools/gen_steps156.py`. See that file's docstring for the program points and the register
correspondence.
-/

namespace {FNS}

open Multi Multi.Framework

theorem RAt.cast {{P R P' R' R''}} (h : RAt P R P' R') (e : R' = R'') : RAt P R P' R'' := e ▸ h
theorem RAtPos.cast {{P R P' R' R''}} (h : RAtPos P R P' R') (e : R' = R'') : RAtPos P R P' R'' :=
  e ▸ h


'''
open(f"{LEAN_DIR}/Steps{SUFFIX}.lean", "w", encoding="utf-8").write(
    hdr + "/-! ## Node lemmas as `RAt` -/\n\n" + "\n".join(out) + "\n/-! ## Steps -/\n\n" + "\n".join(step_out)
    + f"\nend {FNS}\n")
print(len(out), "wrappers,", len(step_out), "steps")
