"""Giuga in 82 states: the verified 83-state table with `g9` and `g1` identified.

In the 83-state machine (`hand_giuga.py`), `g1` is read only on 1 and `g9` only on 0 in every reachable configuration: `g1/0` is the gadget's test of a block of length 1, but the smallest divisor the gadget ever sees is 2 (divisor 1 is the halt endpoint, tested by `DIV_ZERO`), and `g9/1` is Tm25's unused row (the 83's boot row, unused in steady state). The merged state `g9` carries `g9`'s 0-row and `g1`'s 1-row; every other step is identical to the 83's. The boot is new: `g0/0 = 1 R REJ_ERASE` writes a 1 and falls into the rejection cleanup, which within 8 steps reaches a configuration of the 83's own blank-tape run (state and tape identical under the renaming, shifted one cell left), from which the two machines coincide; the first clean divisor entry is at step 29.

    python problems/giuga/hand_giuga_next.py      # writes machines/giuga_next82.tm
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine  # noqa: E402
from bb.minimize import write_nql  # noqa: E402

BASE = HERE / "machines" / "giuga_hand.tm"
MERGE = ("g9", "g1")            # zero-only, one-only
BOOT = ("g0", 0, (1, 1, "REJ_ERASE"))   # state, symbol, (write, dir, next)
BOOT_JOIN_STEPS = 8


def build(**variant) -> NqlMachine:
    base = NqlMachine.load(str(BASE)) if not variant else _variant(**variant)
    names = list(base.names)
    rows = {n: list(r) for n, r in zip(names, base.table)}
    keep, drop = MERGE
    ki, di = names.index(keep), names.index(drop)
    rows[keep][3:] = rows[drop][3:]
    del rows[drop]
    out = [n for n in names if n != drop]
    idx = {n: i for i, n in enumerate(out)}
    ren = lambda t: -1 if t == -1 else idx[keep if t == di else names[t]]
    table = []
    for n in out:
        r = rows[n]
        table.append((r[0], r[1], ren(r[2]), r[3], r[4], ren(r[5])))
    q, s, (w, d, nxt) = BOOT
    r = list(table[idx[q]])
    r[3 * s:3 * s + 3] = [w, d, idx[nxt]]
    table[idx[q]] = tuple(r)
    return NqlMachine(out, table)


def _variant(**kw):
    sys.path.insert(0, str(HERE))
    import hand_giuga  # noqa: E402
    return hand_giuga.build(**kw)


if __name__ == "__main__":
    m = build()
    out = HERE / "machines" / "giuga_next82.tm"
    write_nql(m, str(out))
    print(f"wrote {out}: {m.states} states")
