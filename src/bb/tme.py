"""Shared scaffolding for compiling register programs with Andrew Wade's TMBuilder (resources/turing_machine_explorer), the compiler behind the 432-state ZF machine.

A problem's `<name>_tme.py` subclasses `Program`, writes its `main()` with the helpers below, and calls `cli(...)` to build, export and check. The compiler's constraints, found by experiment on the Markov machine (problems/markov/DESIGN.md §8), are enforced here:

  * decision trees are kept shallow (the instruction pointer is as long as the tree is deep) and the large bootstrap is used, otherwise the IP overruns the register file;
  * a labeled block with explicit break/continue targets must sit next to a single instruction (`[atom, label]` or `[label, atom]`), otherwise its breaks resume at the wrong node; `pairs` enforces this, inserting a no-op increment only when unavoidable;
  * a label's cdr must be non-empty (an empty cdr collapses the block);
  * a `decnz` is not a no-op when it fails. In car position a failure skips the cdr; in the *last* position of a block a failure breaks out of the enclosing loop. So an instruction used only as a label's atom neighbour must be one that always succeeds, an `inc`, or a `decnz` on a register known to be non-zero (see problems/weak_collatz);
  * `add_value` is broken for 2 (use explicit incs); `dec` costs a state per register and is never needed when the value is known to be non-zero (`dec_by`).
"""

from __future__ import annotations

import os
import sys
from typing import Callable

from .repo import ROOT, SCRATCH

sys.path.insert(0, os.path.join(ROOT, "resources", "turing_machine_explorer"))

import TMBuilder  # noqa: E402
from TMBuilder import subroutine  # noqa: E402

try:  # the notes below contain φ, π, ⁿ …; the Windows console defaults to cp1252
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:  # pragma: no cover
    pass

__all__ = ["Program", "subroutine", "pairs", "Lbl", "export", "decode_regs", "cli"]


class Lbl(tuple):
    """A `label(...)` result that contains explicit break/continue targets and therefore needs the
    atom-neighbour placement enforced by `pairs`."""


_NOP: list = [None]        # the no-op register's inc, created on first use
_NOP_BUILDER: list = [None]
NOP_USES: list = []
TREE = "right"             # right | balanced


def pairs(*items):
    """Nest a sequence into 2-element lists, respecting the label-placement rule."""
    items = [x for x in items if x != () and x != []]
    units: list = []
    i = 0
    while i < len(items):
        x = items[i]
        if isinstance(x, Lbl):
            if units and isinstance(units[-1], str):
                units[-1] = [units[-1], x]
                i += 1
            elif i + 1 < len(items) and isinstance(items[i + 1], str):
                units.append([x, items[i + 1]])
                i += 2
            else:
                if _NOP[0] is None:
                    _NOP[0] = _NOP_BUILDER[0].reg("nop").inc
                NOP_USES.append(x)
                units.append([x, _NOP[0]])
                i += 1
        else:
            units.append(x)
            i += 1
    return _balance(units)


def _balance(units):
    if len(units) == 0:
        return []
    if len(units) == 1:
        return units[0] if isinstance(units[0], list) else [units[0], []]
    if len(units) == 2:
        return [units[0], units[1]]
    if TREE == "right":
        return [units[0], _balance(units[1:])]
    mid = len(units) // 2
    return [_balance(units[:mid]), _balance(units[mid:])]


class Program(TMBuilder.TMBuilder):
    """Base class: large bootstrap, the pairing machinery, and register-program helpers."""

    def __init__(self):
        super().__init__()
        _NOP_BUILDER[0] = self
        _NOP[0] = None
        NOP_USES.clear()

    def generate(self):
        super().generate()
        for key in [k for k in self.tm.states if k[0].startswith("0.boot")]:
            del self.tm.states[key]
        for lineno, line in enumerate(TMBuilder.large_bootstrap.splitlines()):
            self.tm.loadline(line, "<large_bootstrap>", lineno)

    # ---- structure

    def lab(self, name, seq):
        return Lbl(self.label(name, seq))

    @staticmethod
    def seq_id(sub):
        """Unwrap a 1-tuple subroutine result to its sequence id, so `label` can re-resolve it."""
        return sub[0] if isinstance(sub, tuple) and len(sub) == 1 else sub

    # ---- arithmetic (all destructive where the value is dead; scratch register `s`)

    @subroutine
    def zero(self, r):
        return [self.while_decnz(r, ())]

    @subroutine
    def move_add(self, src, *dsts):
        """src := 0; each dst += old src."""
        return [self.while_decnz(src, list(d.inc for d in dsts))]

    @subroutine
    def copy_add(self, src, *dsts):
        """each dst += src, src preserved (via scratch `s`)."""
        s = self.reg("s")
        return [
            self.while_decnz(src, s.inc),
            self.while_decnz(s, [src.inc] + list(d.inc for d in dsts)),
        ]

    @subroutine
    def mul_into(self, f, n):
        """f *= n (n preserved). Scratch `s2` holds the old f while it is rebuilt."""
        s2 = self.reg("s2")
        return [
            self.while_decnz(f, s2.inc),
            self.while_decnz(s2, self.copy_add(n, f)),
        ]

    @subroutine
    def pow_into(self, dst, base, e):
        """dst := base ** e (base and e preserved, dst overwritten). Scratch `ce`."""
        ce = self.reg("ce")
        return [
            self.zero(dst), dst.inc,
            self.zero(ce), self.copy_add(e, ce),
            self.while_decnz(ce, self.mul_into(dst, base)),
        ]

    @subroutine
    def sub_flag(self, big, small, flag):
        """big -= small (small preserved). If big < small, big ends at 0 and flag > 0."""
        s = self.reg("s")
        return [
            self.while_decnz(small, s.inc),
            self.while_decnz(s, [small.inc, self.label("chk", [[big.decnz, "break_chk"], flag.inc])]),
        ]

    def dec_by(self, r, n):
        """r -= n, assuming r >= n: bare `decnz` steps (a `decnz` in car position whose register is
        known non-zero just decrements and continues)."""
        return pairs(*([r.decnz] * n))

    def incs(self, r, n):
        return [r.inc] * n

    def if_zero_else(self, name, r, zero_branch, nonzero_branch_atom):
        """If r == 0 run `zero_branch`, else run the single instruction `nonzero_branch_atom`
        (r is left unchanged). Returns a label block; place it next to an atom."""
        return self.lab(name, [[r.decnz, [r.inc, "break_" + name]], zero_branch]) \
            if nonzero_branch_atom is None else \
            self.lab(name, [[r.decnz, pairs(r.inc, nonzero_branch_atom, "break_" + name)], zero_branch])


# ---------------------------------------------------------------- export / decode


def export(tmobj, path: str) -> int:
    """Write the machine in the NQL-style `.tm` format used by bb.nqltm (HALT for missing rows)."""
    names = sorted({st for (st, _) in tmobj.states})
    start = tmobj.start
    names.remove(start)
    names.insert(0, start)
    lines = []
    for st in names:
        row = []
        for sym in ("0", "1"):
            tr = tmobj.states.get((st, sym))
            if tr is None:
                row += [sym, "R", "HALT"]
            else:
                nxt = tr.nextstate if (tr.nextstate, "0") in tmobj.states or (tr.nextstate, "1") in tmobj.states else "HALT"
                row += [tr.write, "R" if tr.direction in "rR>" else "L", nxt]
        lines.append(f"{st.replace(' ', '_')} = {' '.join(row)}")
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return len(names)


def decode_regs(tape: dict, regs: list[str]) -> dict:
    """Registers from the tape: the register file is the rightmost runs of 1s (value = run − 1),
    first-declared register rightmost. `regs` is the declaration order."""
    cells = sorted(tape)
    s = "".join("1" if tape.get(i) else "0" for i in range(cells[0], cells[-1] + 1))
    runs = [len(r) for r in s.split("0") if r]
    return dict(zip(regs, [v - 1 for v in runs[-len(regs):]][::-1]))


def counts(m) -> tuple[int, int, int]:
    total = len(set(state[0] for state in m.tm.states))
    fw = len(set(state[0] for state in m.tm.states if state[0][0] in "0123456789"))
    return fw, total - fw, total


# ---------------------------------------------------------------- harness


def run_variant(build: Callable[..., Program], tag: str, budget: int, **kw):
    """Build a variant, export to scratch, run from the blank tape.

    Returns (states, halted, steps, cells, head), the tape is included because most checks want the registers at the halt."""
    from . import native

    m = build(**kw)
    path = os.path.join(SCRATCH, "tme", f"{tag}.tm")
    n = export(m.tm, path)
    halted, steps, cells, head = native.run(path, budget)
    return n, halted, steps, cells, head


def cli(name: str, build: Callable[..., Program], out_dir: str, rigs: list[dict], budget: int = 100_000_000,
        trace: Callable[[int], bool] | None = None) -> None:
    """Standard command line: build + export the real machine, or `--check` the rigs.

    `rigs` is a list of {"tag", "kw" (build kwargs), "expect_halt", "note"}, the first rig with empty kw is the real machine. `trace(budget)` may run an additional problem-specific check.
    """
    if "--check" in sys.argv:
        args = [a for a in sys.argv[1:] if not a.startswith("--")]
        if args:
            budget = int(args[0])
        ok = True
        for rig in rigs:
            n, halted, steps, _, _ = run_variant(build, f"{name}_{rig['tag']}", budget, **rig.get("kw", {}))
            good = halted == rig["expect_halt"]
            ok &= good
            print(f"  [{rig['tag']}] {n} states: halted={halted} at {steps:,} ({rig['note']})  {'OK' if good else 'MISMATCH'}")
        if trace is not None:
            ok &= trace(budget)
        print("ALL OK" if ok else "FAILURES")
        raise SystemExit(0 if ok else 1)
    m = build()
    fw, dag, total = counts(m)
    print(f"framework {fw}  decision DAG {dag}  total {total}  (no-ops: {len(NOP_USES)})")
    path = os.path.join(out_dir, "machines", f"{name}_tme.tm")
    n = export(m.tm, path)
    print(f"wrote {path} ({n} states)")
