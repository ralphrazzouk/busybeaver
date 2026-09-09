"""Load and run Turing machines in the NQL compiler's ``.tm`` text format.

Each line is one state::

    name = w0 d0 next0 w1 d1 next1

meaning: on reading 0 write ``w0``, move ``d0`` (L/R), go to ``next0``; on reading 1 likewise. Writes must be 0 or 1. ``HALT`` as a next state executes the write and move, then halts. The first nonblank line is the entry state. State names are nonempty tokens without whitespace or ``=``; ``HALT`` is reserved. Spaces and tabs may separate transition tokens, and blank lines are ignored.

This is a plain simulator (no acceleration), sharing the binary file format and execution semantics of ``tools/tmrun/tmrun.rs``.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass


@dataclass
class NqlMachine:
    names: list[str]
    # table[q] = (w0, d0, n0, w1, d1, n1); n == -1 means HALT
    table: list[tuple[int, int, int, int, int, int]]

    @property
    def states(self) -> int:
        return len(self.names)

    @classmethod
    def load(cls, path: str) -> "NqlMachine":
        rows: list[tuple[int, str, list[str]]] = []
        index: dict[str, int] = {}
        with open(path, encoding="utf-8") as f:
            for lineno, line in enumerate(f, 1):
                if not line.strip():
                    continue
                context = f"{path}:{lineno}"
                name, separator, rhs = line.partition("=")
                name = name.strip()
                if not separator:
                    raise ValueError(f"{context}: expected name = w0 d0 next0 w1 d1 next1")
                if not name or name == "HALT" or any(c.isspace() for c in name):
                    raise ValueError(f"{context}: invalid state name {name!r}; HALT is reserved")
                if name in index:
                    raise ValueError(f"{context}: duplicate state name {name!r}")
                parts = rhs.split()
                if len(parts) != 6:
                    raise ValueError(f"{context}: expected six transition tokens")
                for base in (0, 3):
                    if parts[base] not in ("0", "1"):
                        raise ValueError(f"{context}: invalid write symbol {parts[base]!r}; expected 0 or 1")
                    if parts[base + 1] not in ("L", "R"):
                        raise ValueError(f"{context}: invalid direction {parts[base + 1]!r}; expected L or R")
                    if "=" in parts[base + 2]:
                        raise ValueError(f"{context}: invalid target name {parts[base + 2]!r}")
                index[name] = len(rows)
                rows.append((lineno, name, parts))
        if not rows:
            raise ValueError(f"{path}: empty machine; expected at least one state")
        table = []
        for lineno, name, parts in rows:
            for target in (parts[2], parts[5]):
                if target != "HALT" and target not in index:
                    raise KeyError(f"{path}:{lineno}: unknown target {target!r} in state {name!r}; only HALT halts")
            w0, d0, n0, w1, d1, n1 = parts
            table.append((int(w0), 1 if d0 == "R" else -1, -1 if n0 == "HALT" else index[n0],
                          int(w1), 1 if d1 == "R" else -1, -1 if n1 == "HALT" else index[n1]))
        return cls([name for _, name, _ in rows], table)

    def run(self, max_steps: int, report_every: int = 0):
        """Run from the blank tape. Returns (halted, steps, tape dict, head, state)."""
        tape: dict[int, int] = {}
        head = 0
        q = 0
        table = self.table
        n = 0
        while n < max_steps:
            if q == -1:
                return True, n, tape, head, q
            row = table[q]
            if tape.get(head, 0) == 0:
                w, d, nq = row[0], row[1], row[2]
            else:
                w, d, nq = row[3], row[4], row[5]
            if w:
                tape[head] = 1
            else:
                tape.pop(head, None)
            head += d
            q = nq
            n += 1
            if report_every and n % report_every == 0:
                print(f"step {n:>14,d}  cells={len(tape):>8}  state={self.names[q] if q >= 0 else 'HALT'}", file=sys.stderr)
        return q == -1, n, tape, head, q


    def run_fast(self, max_steps: int, chunk: int = 1_000_000):
        """Same as `run` but on a bytearray tape, several times faster.

        The head cannot move more than `chunk` cells in `chunk` steps, so bounds are checked once per chunk instead of once per step. Returns (halted, steps, tape dict, head)."""
        wt: list[int] = []
        dt: list[int] = []
        nt: list[int] = []
        for row in self.table:
            wt += [row[0], row[3]]
            dt += [row[1], row[4]]
            nt += [row[2], row[5]]
        window = 4 * chunk
        tape = bytearray(window)
        head = window // 2
        origin = -head        # tape index `i` is cell `i + origin`
        q = 0
        n = 0
        halted = False
        while n < max_steps and not halted:
            if head < chunk or head >= window - chunk:
                grown = bytearray(window + 2 * chunk)
                grown[chunk:chunk + window] = tape
                tape = grown
                window += 2 * chunk
                head += chunk
                origin -= chunk
            budget = min(chunk, max_steps - n)
            n += budget
            while budget:
                i = q + q + tape[head]
                tape[head] = wt[i]
                head += dt[i]
                q = nt[i]
                budget -= 1
                if q < 0:
                    halted = True
                    n -= budget
                    break
        cells = {i + origin: 1 for i in range(len(tape)) if tape[i]}
        return halted, n, cells, head + origin


def main(argv: list[str]) -> int:
    import argparse

    ap = argparse.ArgumentParser(description="simulate an NQL .tm file from the blank tape")
    ap.add_argument("tm")
    ap.add_argument("--steps", type=int, default=10_000_000)
    ap.add_argument("--report", type=int, default=0, help="print progress every N steps")
    a = ap.parse_args(argv)
    m = NqlMachine.load(a.tm)
    print(f"{a.tm}: {m.states} states")
    halted, steps, tape, head, q = m.run(a.steps, a.report)
    print(f"halted={halted} steps={steps:,} ones={len(tape)} state={m.names[q] if q >= 0 else 'HALT'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
