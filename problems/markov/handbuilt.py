"""Hand-built (assembled) Markov machine, multi-symbol version.

Tape model (see bb.asm): a single contiguous block of non-blank cells starting at cell 0. Each cell's symbol says which register it belongs to; a register's value is the number of its cells. Decremented cells become X (dead); copies are made by marking cells M one at a time, appending to the destination, and unmarking.

Symbols: _ (blank)  Z  V  W  O (=D0)  D  B  G  H  X (dead)  M (mark)

Program: program.py. Every macro starts and ends with the head on cell 0. Build variants with `build(halt_threshold)`; the real machine is 3.

    python handbuilt.py            # build, write machines/ + graph + Lean, test
    python handbuilt.py --check    # test only (used by `python -m bb.check markov`)
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src"))
sys.path.insert(0, HERE)

from bb.asm import Asm, L, R, reachable_pairs, run_collect  # noqa: E402
from program import run as program_run  # noqa: E402

SYMS = ["_", "Z", "V", "W", "O", "D", "B", "G", "H", "X", "M"]

def build(halt_threshold: int = 3) -> Asm:
    a = Asm(SYMS)
    # start: z = 2 (see program.py for why not 1)
    a.st("start", _=("Z", R, "start.z2"))
    a.st("start.z2", _=("Z", L, "start.home"))
    a.home("start.home", "rs.kill.sweep")
    # round start: kill B H D V; D = D0; V = 3
    a.kill("rs.kill", ["B", "H", "D", "V"], "rs.copyD.find")
    a.copy("rs.copyD", "O", "D", 1, "rs.V.a0")
    a.append("rs.V", "V", 3, "xl.B.find")
    # x-loop top: B += 3z; G = D; W = 3
    a.copy("xl.B", "Z", "B", 3, "xl.G.find")
    a.copy("xl.G", "D", "G", 1, "xl.W.a0")
    a.append("xl.W", "W", 3, "yl.test.scan")
    # y-loop: if G == 0 -> hit; G += W; G -= B (fail -> x-next); W += 2
    if halt_threshold == 1:
        a.st("yl.test.scan", G=("same", L, "yl.test.home"), _=("same", R, None))
        a.home("yl.test.home", "yl.addW.find")
    else:
        a.zero_test("yl.test", "G", "yl.addW.find", "hit.home0")
        a.home("hit.home0", "hit.c1")
        for i in range(1, halt_threshold):
            last = i == halt_threshold - 1
            a.st(f"hit.c{i}", H=("same", R, None if last else f"hit.c{i+1}"), _=("H", L, "hit.home"))
        a.home("hit.home", "xn.kill.sweep")
    a.copy("yl.addW", "W", "G", 1, "yl.subB.find")
    a.sub("yl.subB", "B", "G", 1, "yl.W2.a0", "xn.kill.sweep")
    a.append("yl.W2", "W", 2, "yl.test.scan")
    # x-next: kill W G; D += V; D -= 3z (fail -> round end); V += 2
    a.kill("xn.kill", ["W", "G"], "xn.addV.find")
    a.copy("xn.addV", "V", "D", 1, "xn.sub3z.find")
    a.sub("xn.sub3z", "Z", "D", 3, "xn.V2.a0", "re.Z.a0")
    a.append("xn.V2", "V", 2, "xl.B.find")
    # round end: z += 1; D0 += 2z; D0 -= 4
    a.append("re.Z", "Z", 1, "re.O.find")
    a.copy("re.O", "Z", "O", 2, "re.O4.k0")
    # D0 -= 4. The blank branch is unreachable (D0 >= 4 here by invariant); it is sent left
    # into re.O4.home so that these states have the same shape (IsScan) as the kill-one states
    # of `sub`, and the machine has exactly one halting transition (third hit).
    for i in range(4):
        last = i == 3
        a.st(f"re.O4.k{i}", O=("X", L if last else R, "re.O4.home" if last else f"re.O4.k{i+1}"),
             _=("same", L, "re.O4.home"))
    a.home("re.O4.home", "rs.kill.sweep")
    return a


# ---------------------------------------------------------------- simulate







def write_outputs(a: Asm) -> None:
    n = f"markov_{len(a.order)}x{len(SYMS)}"
    with open(os.path.join(HERE, "machines", n + ".txt"), "w", encoding="utf-8") as f:
        f.write(a.to_text("hand-built Markov machine"))
    os.makedirs(os.path.join(ROOT, "assets", "graphs"), exist_ok=True)
    with open(os.path.join(ROOT, "assets", "graphs", n + ".dot"), "w", encoding="utf-8") as f:
        f.write(a.to_dot())
    with open(os.path.join(ROOT, "lean", "BBLadder", "Markov", "Machine73.lean"), "w", encoding="utf-8") as f:
        f.write(a.to_lean("BBLadder.Markov.M73"))
    used = reachable_pairs(a, 3_000_000)
    print(f"  wrote machines/{n}.txt, assets/graphs/{n}.dot, lean/BBLadder/Markov/Machine73.lean")
    print(f"  halting transitions: {a.halting_transitions()}; reachable (state,symbol) pairs: {len(used)}/{len(a.order)*len(SYMS)}")


def main() -> int:
    args = [x for x in sys.argv[1:] if not x.startswith("--")]
    check_only = "--check" in sys.argv
    budget = int(args[0]) if args else 3_000_000
    a = build(3)
    print(f"hand-built Markov machine: {len(a.order)} states, {len(SYMS)} symbols")
    if not check_only:
        write_outputs(a)

    # 1. Compare the event stream (hits per z, D0 at each round start) with program.py.
    events, (halted, steps) = run_collect(a, budget, {"hit.home0": "hit", "rs.kill.sweep": "round"})
    z_reached = 0
    tm_hits: dict[int, int] = {}
    tm_rounds: dict[int, int] = {}
    for lab, _, c in events:
        z = c.get("Z", 0)
        if lab == "round":
            tm_rounds[z] = c.get("O", 0)
            z_reached = z
        else:
            tm_hits[z] = tm_hits.get(z, 0) + 1
    print(f"real machine: halted={halted}, {steps:,} steps, reached round z={z_reached}")
    ref_hits: dict[int, int] = {}
    ref_rounds: dict[int, int] = {}
    for ev, z, val in program_run(z_reached):
        if ev == "hit":
            ref_hits[z] = val
        elif ev == "round":
            ref_rounds[z] = val
    ok = not halted
    for z in range(2, z_reached):          # rounds fully completed
        if tm_hits.get(z, 0) != ref_hits.get(z, 0):
            ok = False
            print(f"  z={z}: TM hits {tm_hits.get(z, 0)} vs program {ref_hits.get(z, 0)}")
    for z in range(2, z_reached + 1):
        if tm_rounds.get(z) != ref_rounds.get(z):
            ok = False
            print(f"  z={z}: TM D0={tm_rounds.get(z)} vs program {ref_rounds.get(z)}")
    print(f"  hits per z (TM): { {z: h for z, h in sorted(tm_hits.items())} }")

    # 2. Rigged thresholds: must halt at z = 2 (threshold 1) and z = 5 (threshold 2).
    for t, expect_z in ((1, 2), (2, 5)):
        at = build(t)
        ev, (h, s) = run_collect(at, budget, {"rs.kill.sweep": "round"})
        z_at_halt = max((c.get("Z", 0) for _, _, c in ev), default=0)
        good = h and z_at_halt == expect_z
        ok &= good
        print(f"threshold {t}: halted={h} at {s:,} steps, z={z_at_halt}  {'OK' if good else 'MISMATCH'}")
    print("ALL OK" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
