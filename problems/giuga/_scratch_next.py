import sys, importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine
SPEC = importlib.util.spec_from_file_location("_h", Path(__file__).with_name("hand_giuga.py"))
H = importlib.util.module_from_spec(SPEC); SPEC.loader.exec_module(H)

m = H.build(reduced=False)
names = m.names
idx = {n: i for i, n in enumerate(names)}
# run from blank, count row reads, and record first candidate index at which each row is read, and last
tape = {}; head = 0; q = 0
reads = {}
first_n = {}; last_n = {}
cand = 1  # candidate counter incremented at NEW_N
steps = 0
NEW_N = idx["NEW_N"]; COPY = idx["COPY"]
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 120
while cand < LIMIT:
    s = tape.get(head, 0)
    if q == NEW_N:
        cand += 1
    key = (names[q], s)
    reads[key] = reads.get(key, 0) + 1
    first_n.setdefault(key, cand)
    last_n[key] = cand
    row = m.table[q]
    w, d, nq = row[3*s:3*s+3]
    if w: tape[head] = 1
    else: tape.pop(head, None)
    head += d; q = nq; steps += 1
    assert q != -1
print("steps", steps, "cand", cand)
zero_only = []; one_only = []; both = []; never = []
for n in names:
    z = (n, 0) in reads; o = (n, 1) in reads
    if z and o: both.append(n)
    elif z: zero_only.append(n)
    elif o: one_only.append(n)
    else: never.append(n)
print("ZERO_ONLY", zero_only)
print("ONE_ONLY", one_only)
print("NEVER", never)
print("BOTH", len(both))
# rows read only during early candidates (dead in steady state)
for k in sorted(reads, key=lambda k: last_n[k]):
    if last_n[k] < LIMIT - 5:
        print("early-only", k, "first", first_n[k], "last", last_n[k], "count", reads[k])
