"""Behavioral checks for placed machines, driven by problems/<name>/problem.yaml.

For each NQL placement: compile the source, run the real machine for its budget (it must not halt), then compile each rig (a source variant with a known answer) and confirm it halts or not as declared. Compiled and assembled non-NQL placements delegate to the source script's --check interface after the stored table's state count is checked against the declaration; NQL placements also compare the fresh compilation with the stored table. Hand-built binary placements check the stored table's count and finite blank-tape prefix without invoking a generator that may only overwrite the artifact; their symbolic proofs and detailed seeded regressions are checked separately.

    python -m bb.check                 # every problem
    python -m bb.check markov brocard  # some
"""

from __future__ import annotations

import os
import subprocess
import sys
import time

from .nql import compile_text
from .nqltm import NqlMachine
from . import native
from .repo import SCRATCH, Placement, Problem, all_problems, load_problem


def check_stored(p: Problem, pl: Placement, built: NqlMachine | None = None) -> bool:
    """The stored artifact is what the ladder reports: its state count must equal the declared one, and a freshly built machine, when there is one, must equal it table for table."""
    if not pl.machine or pl.symbols != 2 or not pl.machine.endswith(".tm"):
        return True
    stored = NqlMachine.load(os.path.join(p.dir, pl.machine))
    ok = True
    if stored.states != pl.states:
        print(f"  [{pl.id}] stored table has {stored.states} states != declared {pl.states}")
        ok = False
    if built is not None and built.table != stored.table:
        print(f"  [{pl.id}] freshly built table differs from stored {pl.machine}")
        ok = False
    return ok


def check_nql(p: Problem, pl: Placement) -> bool:
    src_path = os.path.join(p.dir, pl.source)
    src = open(src_path, encoding="utf-8").read()
    path = os.path.join(SCRATCH, p.name, f"{pl.id}.tm")
    m = compile_text(src, path)
    ok = check_stored(p, pl, NqlMachine.load(path))
    if m.states != pl.states:
        print(f"  [{pl.id}] state count {m.states} != declared {pl.states}")
        ok = False
    t0 = time.time()
    halted, steps, *_ = native.run(path, pl.budget)
    print(f"  [{pl.id}] {m.states} states; real run: halted={halted} in {steps:,} steps ({time.time()-t0:.0f}s)"
          f"  {'OK' if not halted else 'UNEXPECTED HALT'}")
    ok &= not halted
    for i, rig in enumerate(pl.rigs):
        rs = src
        for a, b in rig.subs.items():
            if a not in rs:
                print(f"  [{pl.id}] rig {i}: substitution target not found: {a!r}")
                ok = False
            rs = rs.replace(a, b)
        rig_path = os.path.join(SCRATCH, p.name, f"{pl.id}_rig{i}.tm")
        compile_text(rs, rig_path)
        h, s, *_ = native.run(rig_path, pl.budget)
        good = h == rig.expect_halt
        ok &= good
        print(f"  [{pl.id}] rig {i} ({rig.note}): expect halt={rig.expect_halt}, got {h} at {s:,}  {'OK' if good else 'MISMATCH'}")
    return ok


def check_hand(p: Problem, pl: Placement) -> bool:
    """A bounded artifact check, not a proof or a substitute for the hand-machine regression suite."""
    if pl.symbols != 2:
        print(f"  [{pl.id}] hand: no stored-table checker for {pl.symbols} symbols")
        return False
    path = os.path.join(p.dir, pl.machine)
    machine = NqlMachine.load(path)
    if machine.states != pl.states:
        print(f"  [{pl.id}] state count {machine.states} != declared {pl.states}")
        return False
    print(f"  [{pl.id}] hand: checking stored table, {pl.budget:,}-step blank prefix (not a proof)")
    halted, steps, *_ = native.run(path, pl.budget)
    print(f"  [{pl.id}] hand: halted={halted} after {steps:,} steps"
          f"  {'UNEXPECTED HALT' if halted else 'PREFIX OK'}")
    return not halted


def check_problem(p: Problem) -> bool:
    print(f"== {p.name}: {p.title}")
    ok = True
    for pl in p.placements:
        if pl.method == "nql":
            ok &= check_nql(p, pl)
        elif pl.method == "hand":
            ok &= check_hand(p, pl)
        else:
            ok &= check_stored(p, pl)
            script = os.path.join(p.dir, pl.source)
            if script.endswith(".py"):
                r = subprocess.run([sys.executable, script, "--check", str(pl.budget)], capture_output=True, text=True)
                tail = r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr.strip()[-200:]
                print(f"  [{pl.id}] {pl.method}: {tail}")
                ok &= r.returncode == 0
            else:
                print(f"  [{pl.id}] {pl.method}: no automated check")
    return ok


def main(argv: list[str]) -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    probs = [load_problem(n) for n in argv] if argv else all_problems()
    ok = all([check_problem(p) for p in probs])
    print("ALL OK" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
