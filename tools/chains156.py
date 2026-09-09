"""Group dispatch cycles into register instructions (SEL* then INC/DECNZ) and control rows."""
import json, collections
cyc = json.load(open("lean/cycles156.json"))
chains = []; i = 0
while i < len(cyc):
    c = cyc[i]
    if c["kind"] in ("selFirst", "sel"):
        assert c["kind"] == "selFirst", (i, c)
        j = i; seq = []
        while j < len(cyc) and cyc[j]["kind"] in ("selFirst", "sel"): seq.append(cyc[j]); j += 1
        if j == len(cyc): break                       # trace ended mid-chain
        op = cyc[j]; assert op["kind"] in ("inc", "decPos", "decZero"), (i, op)
        chains.append({"ptr": c["ptr"], "kind": op["kind"], "reg": op["reg"], "n_sel": len(seq),
                       "rows": [x["ptr"] for x in seq] + [op["ptr"]], "next_ptr": op["next_ptr"]})
        i = j + 1
    else:
        assert c["sel_before"] == 202 and c["kind"] not in ("inc", "decPos", "decZero"), c
        chains.append({"ptr": c["ptr"], "kind": c["kind"], "reg": None, "n_sel": 0,
                       "rows": [c["ptr"]], "next_ptr": c["next_ptr"]})
        i += 1
byptr = collections.defaultdict(set)
for ch in chains:
    k = "dec" if ch["kind"] in ("decPos", "decZero") else ch["kind"]
    byptr[ch["ptr"]].add((k, ch["reg"], None if k == "dec" else ch["next_ptr"]))
amb = [p for p, v in byptr.items() if len(v) > 1]
print("chains:", len(chains), " distinct start pointers:", len(byptr), " ambiguous:", len(amb))
print(collections.Counter(ch["kind"] for ch in chains))
print("(register, sels needed):", sorted(collections.Counter((ch["reg"], ch["n_sel"]) for ch in chains if ch["reg"] is not None)))
json.dump(chains, open("lean/chains156.json", "w"))
