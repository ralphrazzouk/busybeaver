"""Render Turing machines as state-transition graphs.

Input is either an NQL ``.tm`` file (any size) or a bbchallenge standard-format string such as ``1RB1LB_1LA0LC_1RZ1LD_1RD0RA``. Output is Graphviz DOT, rendered to svg/png/pdf when ``dot`` is on the PATH (or at the default Windows install location).

Modes
  full      one node per state, one edge per transition (label: read→write,dir)
  cluster   same, but NQL states are boxed by subroutine (main(), transfer(..), ..)
  collapse  one node per subroutine, edges aggregated (readable for 400+ states)

Examples
  python -m bb.viz src/markov/markov.tm --mode collapse -o assets/graphs/markov_collapsed.svg
  python -m bb.viz 1RB1LB_1LA0LC_1RZ1LD_1RD0RA -o assets/graphs/bb4.png
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from bb.nqltm import NqlMachine  # noqa: E402
from bb.tm import HALT, Machine  # noqa: E402

_GROUP_RE = re.compile(r"^([^\[.(]+(?:\([^)]*\))?)")
_COARSE_RE = re.compile(r"^([^\[.(]+)")


def _dot_exe() -> str | None:
    exe = shutil.which("dot")
    if exe:
        return exe
    win = r"C:\Program Files\Graphviz\bin\dot.exe"
    return win if os.path.exists(win) else None


# ----------------------------------------------------------------- loading


def load(spec: str) -> tuple[list[str], list[tuple[int, int, str]], int]:
    """Return (state names, edges as (src, dst, label), halt index).

    dst == halt index means the transition halts. Works for both input kinds.
    """
    if os.path.exists(spec):
        m = NqlMachine.load(spec)
        names = list(m.names)
        halt = len(names)
        edges = []
        for q, (w0, d0, n0, w1, d1, n1) in enumerate(m.table):
            edges.append((q, halt if n0 == -1 else n0, f"0→{w0}{'R' if d0 > 0 else 'L'}"))
            edges.append((q, halt if n1 == -1 else n1, f"1→{w1}{'R' if d1 > 0 else 'L'}"))
        return names, edges, halt
    m = Machine.parse(spec)
    names = ["ABCDEFGHIJKLMNOPQRSTUVWXY"[q] for q in range(m.states)]
    halt = len(names)
    edges = []
    for q in range(m.states):
        for s in range(m.symbols):
            t = m.get(q, s)
            if t is None:
                edges.append((q, halt, f"{s}→halt"))
            else:
                dst = halt if t.to == HALT else t.to
                edges.append((q, dst, f"{s}→{t.write}{'R' if t.move > 0 else 'L'}"))
    return names, edges, halt


def group_of(name: str, coarse: bool = False) -> str:
    m = (_COARSE_RE if coarse else _GROUP_RE).match(name)
    return m.group(1) if m else name


# ------------------------------------------------------------------- DOT


def _esc(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def dot_full(names, edges, halt, cluster: bool, layout: str) -> str:
    # Curved splines fail to route on graphs this size; polylines are robust.
    splines = "true" if len(names) <= 60 else "polyline"
    out = [f'digraph TM {{\n  rankdir=LR; overlap=false; splines={splines}; nodesep=0.3; ranksep=0.6;',
           '  node [shape=circle, fontsize=10, fontname="Helvetica"];',
           '  edge [fontsize=8, fontname="Helvetica"];',
           '  start [shape=point];']
    merged: dict[tuple[int, int], list[str]] = defaultdict(list)
    for s, d, lab in edges:
        merged[(s, d)].append(lab)

    def node(q: int) -> str:
        style = ' style=filled fillcolor="#dde8ff"' if q == 0 else ""
        return f'  n{q} [label="{_esc(names[q])}"{style}];'

    if cluster:
        groups: dict[str, list[int]] = defaultdict(list)
        for q, n in enumerate(names):
            groups[group_of(n)].append(q)
        for i, (g, qs) in enumerate(sorted(groups.items())):
            out.append(f'  subgraph cluster_{i} {{ label="{_esc(g)}"; style=rounded; color="#999999"; fontname="Helvetica";')
            out.extend("  " + node(q) for q in qs)
            out.append("  }")
    else:
        out.extend(node(q) for q in range(len(names)))
    out.append('  halt [label="HALT", shape=doublecircle, style=filled, fillcolor="#ffd6d6"];')
    out.append("  start -> n0;")
    for (s, d), labs in merged.items():
        dst = "halt" if d == halt else f"n{d}"
        color = ' color="#c00000"' if d == halt else ""
        out.append(f'  n{s} -> {dst} [label="{_esc(" / ".join(labs))}"{color}];')
    out.append("}")
    return "\n".join(out)


def dot_collapsed(names, edges, halt, layout: str, coarse: bool = False) -> str:
    del layout  # chosen at render time via -K
    grp = [group_of(n, coarse) for n in names]
    size = Counter(grp)
    agg: Counter[tuple[str, str]] = Counter()
    for s, d, _ in edges:
        gs = grp[s]
        gd = "HALT" if d == halt else grp[d]
        if gs != gd:
            agg[(gs, gd)] += 1
    out = ['digraph TM {\n  rankdir=LR; overlap=false; splines=true; nodesep=0.4; ranksep=0.8;',
           '  node [shape=box, style="rounded,filled", fillcolor="#f4f4f4", fontsize=10, fontname="Helvetica"];',
           '  edge [fontsize=8, fontname="Helvetica"];', '  start [shape=point];']
    ids = {g: f"g{i}" for i, g in enumerate(sorted(size))}
    for g, n in sorted(size.items()):
        fill = ' fillcolor="#dde8ff"' if g == grp[0] else ""
        out.append(f'  {ids[g]} [label="{_esc(g)}\\n{n} state{"s" if n != 1 else ""}"{fill}];')
    out.append('  HALT [shape=doublecircle, fillcolor="#ffd6d6"];')
    out.append(f"  start -> {ids[grp[0]]};")
    for (gs, gd), n in sorted(agg.items()):
        dst = "HALT" if gd == "HALT" else ids[gd]
        color = ' color="#c00000"' if gd == "HALT" else ""
        out.append(f'  {ids[gs]} -> {dst} [label="{n}", penwidth={1 + min(n, 20) / 6:.2f}{color}];')
    out.append("}")
    return "\n".join(out)


# ------------------------------------------------------------------ render


def render(dot_src: str, out_path: str, layout: str) -> str:
    base, ext = os.path.splitext(out_path)
    ext = ext.lstrip(".") or "svg"
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    dot_path = base + ".dot"
    with open(dot_path, "w", encoding="utf-8") as f:
        f.write(dot_src)
    exe = _dot_exe()
    if not exe:
        print(f"graphviz 'dot' not found; wrote {dot_path} only", file=sys.stderr)
        return dot_path
    for engine in (layout, "fdp", "sfdp"):
        r = subprocess.run([exe, f"-K{engine}", f"-T{ext}", dot_path, "-o", out_path],
                           capture_output=True, text=True)
        if r.returncode == 0:
            if engine != layout:
                print(f"note: '{layout}' layout failed, rendered with '{engine}'", file=sys.stderr)
            return out_path
    print(f"graphviz failed for every engine; last error:\n{r.stderr[-2000:]}", file=sys.stderr)
    return dot_path


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("machine", help=".tm file or standard-format string")
    ap.add_argument("-o", "--out", default=None, help="output file (.svg/.png/.pdf); default <name>.svg next to input")
    ap.add_argument("--mode", choices=["full", "cluster", "collapse", "coarse"], default=None,
                    help="default: full for <= 60 states, collapse otherwise. coarse = one node per function name")
    ap.add_argument("--layout", default="dot", help="dot | sfdp | neato | fdp | circo")
    a = ap.parse_args(argv)

    names, edges, halt = load(a.machine)
    mode = a.mode or ("full" if len(names) <= 60 else "collapse")
    if mode in ("collapse", "coarse"):
        src = dot_collapsed(names, edges, halt, a.layout, coarse=(mode == "coarse"))
    else:
        src = dot_full(names, edges, halt, cluster=(mode == "cluster"), layout=a.layout)

    if a.out is None:
        stem = os.path.splitext(os.path.basename(a.machine))[0] if os.path.exists(a.machine) else a.machine[:24]
        a.out = os.path.join("assets", "graphs", f"{stem}_{mode}.svg")
    path = render(src, a.out, a.layout)
    print(f"{len(names)} states, {len(edges)} transitions, mode={mode} -> {path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
