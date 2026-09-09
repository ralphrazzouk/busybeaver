"""Trace the 156-state Markov machine at the dispatch point and emit the register-level cycle table used to generate Lean lemmas.

At every visit to main().0 we record the *written* pointer (cells after the marker up to the last 1 before the gap), the register file (202 values) and the selection. Between visits the machine performs exactly one framework operation; we classify it from the state sequence and check the register effect against the classification. Output: lean/cycles156.json, a list of cycles {ptr, kind, sel_before, sel_after, reg, next_ptr}."""
import json, sys, collections
sys.path.insert(0, "src")
from bb.nqltm import NqlMachine

m = NqlMachine.load("problems/markov/machines/markov_tme.tm")
names, table = m.names, m.table
STEPS = int(sys.argv[1]) if len(sys.argv) > 1 else 2_500_000

def read_ptr(tape, marker):
    p = marker + 1; out = []; zeros = 0
    while True:
        a = tape.get(p, 0)
        if a == 0:
            zeros += 1
            if zeros >= 5: break
        else: zeros = 0
        out.append(a); p += 1
    while out and out[-1] == 0: out.pop()
    return "".join(map(str, out))

def read_file(tape, marker):
    """(regs, sel): regs[i] = run length − 1; sel = index preceded by `00`, else len(regs)."""
    p = marker + 1; zeros = 0
    while True:
        a = tape.get(p, 0)
        if a == 0:
            zeros += 1
            if zeros >= 5:
                while tape.get(p, 0) == 0: p += 1
                break
        else: zeros = 0
        p += 1
    regs = []; sel = None
    while True:
        run = 0
        while tape.get(p, 0) == 1: run += 1; p += 1
        regs.append(run - 1); z = 0
        while tape.get(p, 0) == 0 and z < 3: z += 1; p += 1
        if z >= 3: break
        if z == 2: sel = len(regs)
    return regs, (sel if sel is not None else len(regs))

tape = {}; head = 0; q = 0
cycles = []; cur = None; seen_states = []
for step in range(STEPS):
    nm = names[q]
    if nm == "main().0":
        marker = head - 1
        regs, sel = read_file(tape, marker)
        ptr = read_ptr(tape, marker)
        if cur is not None:
            cur["next_ptr"] = ptr; cur["regs_after"] = regs; cur["sel_after"] = sel
            cycles.append(cur)
        cur = {"ptr": ptr, "regs_before": regs, "sel_before": sel, "states": []}
        seen_states = []
    elif cur is not None:
        if nm in ("1.sel", "1.inc", "1.decnz", "6.break.1", "6.break.4", "6.continue.1") and nm not in cur["states"]:
            cur["states"].append(nm)
        if nm == "6.continue.0" and not cur["states"]:
            cur["states"].append("6.continue.0")
    w0, d0, n0, w1, d1, n1 = table[q]
    w, d, nq = (w0, d0, n0) if tape.get(head, 0) == 0 else (w1, d1, n1)
    if w: tape[head] = 1
    else: tape.pop(head, None)
    head += d
    if nq == -1: print("HALT", step); break
    q = nq

# classify and verify register effects
out = []
for c in cycles:
    st = c["states"]; rb, ra = c["regs_before"], c["regs_after"]; sb, sa = c["sel_before"], c["sel_after"]
    diff = [(i, ra[i] - rb[i]) for i in range(len(rb)) if ra[i] != rb[i]]
    if "1.inc" in st:
        kind = "inc"; assert diff == [(sb, 1)] and sa == len(rb), c; reg = sb
    elif "1.decnz" in st:
        if "6.break.1" in st:
            kind = "decZero"; assert not diff and rb[sb] == 0 and sa == len(rb), c
        else:
            kind = "decPos"; assert diff == [(sb, -1)] and sa == len(rb), c
        reg = sb
    elif "1.sel" in st:
        kind = "selFirst" if sb == len(rb) else "sel"; assert not diff and sa == sb - 1, c
        reg = sa
    elif "6.continue.1" in st: kind = "cont1"; reg = None; assert not diff
    elif "6.break.4" in st: kind = "brk4"; reg = None; assert not diff
    elif "6.break.1" in st: kind = "brk1"; reg = None; assert not diff
    elif "6.continue.0" in st: kind = "cont0"; reg = None; assert not diff
    else: raise SystemExit(("unclassified", c["ptr"], st))
    out.append({"ptr": c["ptr"], "kind": kind, "reg": reg, "sel_before": sb, "sel_after": sa,
                "next_ptr": c["next_ptr"]})
json.dump(out, open("lean/cycles156.json", "w"))
kinds = collections.Counter(o["kind"] for o in out)
print(len(out), "cycles;", dict(kinds))
print("registers touched:", sorted({o["reg"] for o in out if o["kind"] in ("inc", "decPos", "decZero")}))
print("index 132 ever changed:", any(c["regs_before"][132] != 1 for c in cycles))
