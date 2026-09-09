"""A tiny assembler for multi-symbol Turing machines built from named states and macros.

Model: a single contiguous block of non-blank cells starting at cell 0, growing to the right; blank is symbol index 0; "home" is cell 0. Each register is a symbol and its value is the number of cells carrying it. Macros start and end with the head at home unless documented otherwise.

    asm = Asm(["_", "Z", "V", "X", "M"])
    asm.copy("c", "Z", "V", 2, nxt="k.sweep")
    ...
    table = asm.to_table()          # for simulation
    text  = asm.to_text()           # human-readable
    dot   = asm.to_dot()            # Graphviz
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field

L, R = -1, 1
Trans = tuple[str, int, str | None]   # (write, move, next); next None = halt


@dataclass
class Asm:
    syms: list[str]
    dead: str = "X"
    mark: str = "M"
    states: dict[str, dict[str, Trans]] = field(default_factory=dict)
    order: list[str] = field(default_factory=list)

    def __post_init__(self):
        self.sym = {s: i for i, s in enumerate(self.syms)}
        assert self.syms[0] == "_", "symbol 0 must be the blank '_'"

    # ------------------------------------------------------------ core

    def st(self, name: str, default: Trans = ("same", R, "self"), **tr: Trans) -> str:
        """Define a state. `tr` maps symbol -> (write, move, next); others use `default`.
        write 'same' keeps the symbol; next 'self' loops; next None halts."""
        if name in self.states:
            raise ValueError(f"duplicate state {name}")
        row = {}
        for s in self.syms:
            w, m, n = tr.get(s, default)
            row[s] = (s if w == "same" else w, m, name if n == "self" else n)
        self.states[name] = row
        self.order.append(name)
        return name

    # ------------------------------------------------------------ macros

    def home(self, name: str, nxt: str) -> str:
        """Move left to the blank at cell -1, then step onto cell 0."""
        return self.st(name, default=("same", L, "self"), _=("same", R, nxt))

    def append(self, name: str, Q: str, k: int, nxt: str) -> str:
        """Append k cells of Q at the right end; back home."""
        for i in range(k):
            last = i == k - 1
            self.st(f"{name}.a{i}", _=(Q, L if last else R, f"{name}.home" if last else f"{name}.a{i+1}"))
        self.home(f"{name}.home", nxt)
        return f"{name}.a0"

    def kill(self, name: str, syms: list[str], nxt: str) -> str:
        """Turn every cell of the given registers into the dead symbol; back home."""
        self.st(f"{name}.sweep", _=("same", L, f"{name}.home"), **{s: (self.dead, R, "self") for s in syms})
        self.home(f"{name}.home", nxt)
        return f"{name}.sweep"

    def copy(self, name: str, P: str, Q: str, k: int, nxt: str) -> str:
        """For each cell of P append k cells of Q (P preserved via marking)."""
        M = self.mark
        find = f"{name}.find"
        self.st(find, **{P: (M, R, f"{name}.a0")}, _=("same", L, f"{name}.unmark"))
        for i in range(k):
            last = i == k - 1
            self.st(f"{name}.a{i}", _=(Q, L if last else R, f"{name}.home" if last else f"{name}.a{i+1}"))
        self.home(f"{name}.home", find)
        self.st(f"{name}.unmark", default=("same", L, "self"), **{M: (P, L, "self")}, _=("same", R, nxt))
        return find

    def sub(self, name: str, P: str, Q: str, k: int, ok: str, fail: str) -> str:
        """For each cell of P kill k cells of Q. Requires: every Q cell lies right of every P cell. Underflow: unmark P and continue at `fail`; otherwise at `ok`."""
        M = self.mark
        find = f"{name}.find"
        self.st(find, **{P: (M, R, f"{name}.k0")}, _=("same", L, f"{name}.unmark_ok"))
        for i in range(k):
            last = i == k - 1
            self.st(f"{name}.k{i}", **{Q: (self.dead, L if last else R, f"{name}.home" if last else f"{name}.k{i+1}")},
                    _=("same", L, f"{name}.unmark_fail"))
        self.home(f"{name}.home", find)
        self.st(f"{name}.unmark_ok", default=("same", L, "self"), **{M: (P, L, "self")}, _=("same", R, ok))
        self.st(f"{name}.unmark_fail", default=("same", L, "self"), **{M: (P, L, "self")}, _=("same", R, fail))
        return find

    def zero_test(self, name: str, Q: str, nonzero: str, zero: str) -> str:
        """Scan for Q. Found: home, then `nonzero`. Not found: `zero` with the head on the last block cell."""
        self.st(f"{name}.scan", **{Q: ("same", L, f"{name}.home")}, _=("same", L, zero))
        self.home(f"{name}.home", nonzero)
        return f"{name}.scan"

    # ------------------------------------------------------------ export

    def index(self, name: str) -> int:
        return self.order.index(name)

    def to_table(self) -> list[tuple[int, int, int] | None]:
        idx = {n: i for i, n in enumerate(self.order)}
        table = []
        for n in self.order:
            for s in self.syms:
                w, m, nx = self.states[n][s]
                table.append(None if nx is None else (self.sym[w], m, idx[nx]))
        return table

    def halting_transitions(self) -> list[tuple[str, str]]:
        return [(n, s) for n in self.order for s in self.syms if self.states[n][s][2] is None]

    def to_text(self, title: str = "") -> str:
        lines = [f"# {title or 'assembled machine'}: {len(self.order)} states, {len(self.syms)} symbols",
                 "# symbols: " + " ".join(self.syms), "# entry: write move next   (move L/R, next '-' = halt)", ""]
        w = max(len(n) for n in self.order)
        for n in self.order:
            cells = []
            for s in self.syms:
                wr, m, nx = self.states[n][s]
                cells.append(f"{wr}{'L' if m < 0 else 'R'}{nx if nx else '-'}")
            lines.append(f"{n:<{w}}  " + "  ".join(cells))
        return "\n".join(lines) + "\n"

    def to_dot(self) -> str:
        groups = defaultdict(list)
        for n in self.order:
            groups[n.split(".")[0]].append(n)
        ids = {n: f"s{i}" for i, n in enumerate(self.order)}
        out = ['digraph M {', '  rankdir=LR; splines=polyline; nodesep=0.25; ranksep=0.5;',
               '  node [shape=box, style="rounded,filled", fillcolor="#f4f4f4", fontsize=9, fontname="Helvetica"];',
               '  edge [fontsize=7, fontname="Helvetica"];', '  start [shape=point];',
               '  HALT [shape=doublecircle, fillcolor="#ffd6d6"];']
        for gi, (g, ns) in enumerate(groups.items()):
            out.append(f'  subgraph cluster_{gi} {{ label="{g}"; style=rounded; color="#999999"; fontname="Helvetica";')
            for n in ns:
                fill = ' fillcolor="#dde8ff"' if n == self.order[0] else ""
                out.append(f'    {ids[n]} [label="{n}"{fill}];')
            out.append("  }")
        out.append(f"  start -> {ids[self.order[0]]};")
        for n in self.order:
            merged = defaultdict(list)
            for s in self.syms:
                wr, m, nx = self.states[n][s]
                if nx == n and wr == s:
                    continue
                merged[nx].append(s if wr == s else f"{s}→{wr}")
            for nx, labs in merged.items():
                dst = "HALT" if nx is None else ids[nx]
                color = ' color="#c00000"' if nx is None else ""
                out.append(f'  {ids[n]} -> {dst} [label="{",".join(labs)}"{color}];')
        out.append("}")
        return "\n".join(out)

    def to_lean(self, namespace: str, core_import: str = "BBLadder.Core.Multi") -> str:
        """Lean module defining the machine over `Fin k` symbols (table as a parsed string)."""
        rows = []
        for n in self.order:
            for s in self.syms:
                w, m, nx = self.states[n][s]
                rows.append("-" if nx is None else f"{self.sym[w]}{'R' if m > 0 else 'L'}{self.index(nx)}")
        body = "\n".join(" ".join(rows[i:i + 22]) for i in range(0, len(rows), 22))
        return f"""import {core_import}

/-! Generated by src/bb/asm.py (Asm.to_lean). Do not edit by hand.

Entry `k*q + s` of the table is the transition of state `q` on symbol `s` (k = {len(self.syms)} symbols, in the order {' '.join(self.syms)}): `-` for undefined (halt), otherwise `<write><L|R><target>`. -/

namespace {namespace}

abbrev n : ℕ := {len(self.order)}
abbrev k : ℕ := {len(self.syms)}

def rawTable : String := "
{body}"

def table : Array (Option (ℕ × Multi.Stmt k)) :=
  ((rawTable.split Char.isWhitespace).filter (· ≠ "") |>.map (Multi.parseEntry k)).toArray

theorem table_size : table.size = n * k := by native_decide
theorem table_wf : ∀ e ∈ table.toList, ∀ t ∈ e, t.1 < n := by native_decide

def machine : Multi.Machine n k := Multi.ofTable n k table

def stateNames : Array String := ("{' '.join(self.order)}".splitOn " ").toArray

end {namespace}
"""


# ---------------------------------------------------------------- simulation


def simulate(asm: Asm, max_steps: int, watch: dict[str, str] | None = None):
    """Run from the blank tape. Yields (label, step, symbol-counts) on each *entry*
    into a watched state. The generator's return value is (halted, steps)."""
    table = asm.to_table()
    k = len(asm.syms)
    idx = {n: i for i, n in enumerate(asm.order)}
    watch_idx = {idx[n]: lab for n, lab in (watch or {}).items()}
    tape: dict[int, int] = {}
    head, q, n, prev = 0, 0, 0, -1
    while n < max_steps:
        if q in watch_idx and q != prev:
            counts: dict[str, int] = {}
            for v in tape.values():
                counts[asm.syms[v]] = counts.get(asm.syms[v], 0) + 1
            yield watch_idx[q], n, counts
        prev = q
        t = table[q * k + tape.get(head, 0)]
        if t is None:
            return True, n + 1
        w, m, nq = t
        if w:
            tape[head] = w
        else:
            tape.pop(head, None)
        head += m
        q = nq
        n += 1
    return False, n


def run_collect(asm: Asm, max_steps: int, watch: dict[str, str] | None = None):
    gen = simulate(asm, max_steps, watch)
    events = []
    try:
        while True:
            events.append(next(gen))
    except StopIteration as e:
        return events, e.value


def reachable_pairs(asm: Asm, steps: int) -> set[tuple[int, int]]:
    """(state, symbol) pairs actually read in the first `steps` steps from the blank tape."""
    table = asm.to_table()
    k = len(asm.syms)
    used, tape, head, q = set(), {}, 0, 0
    for _ in range(steps):
        s = tape.get(head, 0)
        used.add((q, s))
        t = table[q * k + s]
        if t is None:
            break
        w, m, nq = t
        if w:
            tape[head] = w
        else:
            tape.pop(head, None)
        head += m
        q = nq
    return used
