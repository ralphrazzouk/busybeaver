"""Register values at the dispatch point, by CFG node, for the first N steps."""
import sys, json
sys.path.insert(0, "src"); sys.stdout.reconfigure(encoding="utf-8")
from bb.nqltm import NqlMachine
m = NqlMachine.load("problems/markov/machines/markov_tme.tm"); names, table = m.names, m.table
cfg = json.load(open("lean/cfg156.json")); lab = cfg["labels"]
REGN = ["s", "f", "hr", "e", "g", "e0", "c", "d", "d0", "z"]

def read_file(tape, marker):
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
    regs = []
    while True:
        run = 0
        while tape.get(p, 0) == 1: run += 1; p += 1
        regs.append(run - 1); z = 0
        while tape.get(p, 0) == 0 and z < 3: z += 1; p += 1
        if z >= 3: return regs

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

def visits(steps):
    tape = {}; head = 0; q = 0; out = []
    for step in range(steps):
        if names[q] == "main().0":
            P = read_ptr(tape, head - 1)
            r = read_file(tape, head - 1)[192:]
            out.append((lab.get(P, "?" + P), dict(zip(REGN, r))))
        w0, d0, n0, w1, d1, n1 = table[q]; w, d, nq = (w0, d0, n0) if tape.get(head, 0) == 0 else (w1, d1, n1)
        if w: tape[head] = 1
        else: tape.pop(head, None)
        head += d; q = nq
    return out

if __name__ == "__main__":
    V = visits(int(sys.argv[1]) if len(sys.argv) > 1 else 1_200_000)
    print("first 3 visits:", V[:3])
    for L in sys.argv[2:] or ["N1", "N45", "N61", "N62"]:
        print(L)
        for l, r in [x for x in V if x[0] == L][:8]: print("   ", r)
