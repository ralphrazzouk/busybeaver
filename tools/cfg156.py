"""Static register-level control-flow graph of the 156-state Markov machine.

Explores every pointer reachable at the dispatch point (main().0) from the empty pointer, taking BOTH branches of every decnz, using only the transition table: the walk along the pointer through the decision DAG, the car-descent past its end, the exit row, and the pointer surgery (`breakIP k`) each exit kind performs. No register values and no simulation are involved, so the result is the complete graph, including branches a finite run never takes.

Output lean/cfg156.json: nodes {ptr: {kind, reg, succ:{...}, chain:[pointers of the SEL cycles]}}.
"""
import json, sys, collections, os
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, "src"); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbcfg import C, NREG as _NREG, IDX as _REG, JSON
from bb.nqltm import NqlMachine

m = NqlMachine.load(C["tm"])
names, table = m.names, m.table
IDX = {n: i for i, n in enumerate(names)}
DAG0 = IDX["main().0"]
NREG = _NREG
def is_dag(i): return i >= 0 and (not names[i][0].isdigit() or names[i].startswith("3."))

def break_ip(k, P):
    """breakIP k on the pointer string P (erase k+1 levels, flip the car-bit above)."""
    p = list(P)
    for _ in range(k + 1):
        while p and p[-1] == "1": p.pop()
        assert p and p[-1] == "0", (k, P)
        p.pop()
    return "".join(p) + "1"

def norm(P):
    """Trailing car-descents are gap: the written pointer at main().0 never ends in 0."""
    return P.rstrip("0")

def one_cycle(P):
    """From written pointer P at main().0: (kind, walked_pointer, successors dict)."""
    q = DAG0; i = 0; walked = []
    while True:
        b = P[i] if i < len(P) else "0"
        w0, d0, n0, w1, d1, n1 = table[q]
        nq = n0 if b == "0" else n1
        walked.append(b)
        if nq < 0: return "halt", "".join(walked), {}
        nm = names[nq]
        if is_dag(nq): q = nq; i += 1; continue
        W = "".join(walked)
        if nm == "1.sel":                          # car branch, descent
            assert b == "0" and i >= len(P)
            return "sel", W, {"next": W[:-1] + "1"}
        assert b == "1" and i == len(P) - 1, (P, nm)   # cdr branch on the pointer's last cell
        if nm == "1.inc":    return "inc", W, {"next": break_ip(0, P)}
        if nm == "1.decnz":  return "dec", W, {"pos": break_ip(0, P), "zero": break_ip(1, P)}
        if nm == "6.continue.0": return "cont0", W, {"next": norm(P[:-1])}
        if nm == "6.continue.1": return "cont1", W, {"next": norm(P[:-2])}
        if nm == "6.continue.2":
            assert P.endswith("1011"), P
            return "cont2", W, {"next": norm(P[:-4])}
        if nm.startswith("6.break."):
            k = int(nm.split(".")[-1]); return f"brk{k}", W, {"next": break_ip(k, P[:-1])}
        raise SystemExit(("unknown exit", P, nm))

nodes = collections.OrderedDict()
work = [""]
while work:
    P = work.pop(0)
    if P in nodes: continue
    # a register instruction is a chain of SELs then the op; follow it
    sel = NREG; chain = []; cur = P
    while True:
        kind, W, succ = one_cycle(cur)
        if kind == "sel":
            chain.append((cur, W)); sel -= 1; cur = succ["next"]; continue
        break
    node = {"kind": kind, "reg": sel if kind in ("inc", "dec") else None, "n_sel": len(chain),
            "chain": [c for c, _ in chain], "walked": [w for _, w in chain], "op_ptr": cur,
            "op_walked": W, "succ": succ}
    assert (kind in ("inc", "dec")) == (len(chain) > 0), (P, kind, chain)
    nodes[P] = node
    for s in succ.values(): work.append(s)

lab = {p: f"N{i}" for i, p in enumerate(nodes)}
REG = _REG
for p, n in nodes.items():
    s = n["succ"]; r = REG.get(n["reg"], "")
    if n["kind"] == "dec":
        print(f"{lab[p]:5s} {p:32s} decnz {r:3s} pos→{lab[s['pos']]:5s} zero→{lab[s['zero']]}")
    elif n["kind"] == "halt":
        print(f"{lab[p]:5s} {p:32s} HALT")
    else:
        print(f"{lab[p]:5s} {p:32s} {n['kind']:5s} {r:3s} →{lab[s['next']]}")
print(len(nodes), "nodes;", collections.Counter(n["kind"] for n in nodes.values()))
json.dump({"nodes": nodes, "labels": lab}, open(JSON("cfg"), "w"), indent=0)
