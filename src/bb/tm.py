"""Minimal Turing machine model in the bbchallenge "standard format".

A machine with n states and k symbols is written as n groups separated by ``_``, one group per state (A, B, C, ...). Each group has k transitions of three characters ``<write><move><next>``, one per read symbol (0, 1, 2, ...). ``---`` is an undefined transition (halts), and a next-state of ``Z`` (or any letter beyond the state count) also halts. Example, the BB(4) champion::

    1RB1LB_1LA0LC_1RZ1LD_1RD0RA

Semantics: a defined nonhalting step writes, moves, then changes state. Undefined transitions and explicit HALT destinations stop before any write or move, matching the Lean Option-based model. The terminal attempt counts as one step in run(). This differs from bb.nqltm and the native .tm simulator, which execute an explicit HALT transition's write and move; halting time agrees but final tape/head can differ. The tape is initially all zeros and the machine starts in state A.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Iterator

HALT = -1
LEFT = -1
RIGHT = 1

_STATE_LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXY"


@dataclass(frozen=True)
class Transition:
    write: int
    move: int  # LEFT or RIGHT
    to: int  # state index, or HALT

    def __str__(self) -> str:
        if self.to == HALT:
            nxt = "Z"
        else:
            nxt = _STATE_LETTERS[self.to]
        return f"{self.write}{'L' if self.move == LEFT else 'R'}{nxt}"


@dataclass(frozen=True)
class Machine:
    states: int
    symbols: int
    # table[(state, symbol)] is None for an undefined (halting) transition
    table: tuple[Transition | None, ...]

    # ------------------------------------------------------------------ parsing

    @classmethod
    def parse(cls, text: str) -> "Machine":
        text = text.strip()
        groups = text.split("_")
        states = len(groups)
        if any(len(g) % 3 != 0 or len(g) == 0 for g in groups):
            raise ValueError(f"malformed machine string: {text!r}")
        symbols = len(groups[0]) // 3
        if any(len(g) // 3 != symbols for g in groups):
            raise ValueError("all states must have the same number of symbols")
        if states > len(_STATE_LETTERS):
            raise ValueError(f"at most {len(_STATE_LETTERS)} states supported by the letter format")

        table: list[Transition | None] = []
        for g in groups:
            for i in range(symbols):
                t = g[3 * i : 3 * i + 3]
                if t == "---":
                    table.append(None)
                    continue
                w, d, s = t
                if not w.isdigit() or int(w) >= symbols:
                    raise ValueError(f"bad write symbol in {t!r}")
                if d not in "LR":
                    raise ValueError(f"bad direction in {t!r}")
                if s == "Z" or s not in _STATE_LETTERS[:states]:
                    # 'Z' or any out-of-range letter is a halt.
                    if s != "Z" and s not in _STATE_LETTERS:
                        raise ValueError(f"bad next state in {t!r}")
                    to = HALT
                else:
                    to = _STATE_LETTERS.index(s)
                table.append(Transition(int(w), LEFT if d == "L" else RIGHT, to))
        return cls(states, symbols, tuple(table))

    def __str__(self) -> str:
        out = []
        for q in range(self.states):
            out.append(
                "".join(
                    "---" if t is None else str(t)
                    for t in self.table[q * self.symbols : (q + 1) * self.symbols]
                )
            )
        return "_".join(out)

    def get(self, state: int, symbol: int) -> Transition | None:
        return self.table[state * self.symbols + symbol]

    # ------------------------------------------------------------- structure

    def reachable_states(self) -> set[int]:
        """States reachable from A by following transitions regardless of the tape."""
        seen = {0}
        todo = deque([0])
        while todo:
            q = todo.popleft()
            for s in range(self.symbols):
                t = self.get(q, s)
                if t is not None and t.to != HALT and t.to not in seen:
                    seen.add(t.to)
                    todo.append(t.to)
        return seen

    def canonical(self) -> "Machine":
        """Relabel states in breadth-first order of first reference.

        Two machines that differ only by a permutation of the non-start states (and by the choice of *which* undefined/halt transition is used) have the same canonical form, so this is a cheap isomorphism test. Unreachable states are dropped.
        """
        order: dict[int, int] = {0: 0}
        todo = deque([0])
        while todo:
            q = todo.popleft()
            for s in range(self.symbols):
                t = self.get(q, s)
                if t is not None and t.to != HALT and t.to not in order:
                    order[t.to] = len(order)
                    todo.append(t.to)
        inv = sorted(order, key=order.get)  # new index -> old index
        table: list[Transition | None] = []
        for old in inv:
            for s in range(self.symbols):
                t = self.get(old, s)
                if t is None:
                    table.append(None)
                else:
                    table.append(
                        Transition(t.write, t.move, HALT if t.to == HALT else order[t.to])
                    )
        return Machine(len(inv), self.symbols, tuple(table))

    def isomorphic(self, other: "Machine") -> bool:
        return self.canonical() == other.canonical()


# --------------------------------------------------------------- simulation


@dataclass
class Config:
    state: int
    head: int
    tape: dict[int, int]
    steps: int

    def read(self) -> int:
        return self.tape.get(self.head, 0)

    def ones(self) -> int:
        """Number of non-zero cells (the Σ score for 2-symbol machines)."""
        return sum(1 for v in self.tape.values() if v != 0)

    def render(self, radius: int | None = None) -> str:
        """Tape as a string with the head cell in brackets."""
        if not self.tape:
            lo, hi = self.head, self.head
        else:
            lo, hi = min(self.tape), max(self.tape)
        lo, hi = min(lo, self.head), max(hi, self.head)
        if radius is not None:
            lo, hi = max(lo, self.head - radius), min(hi, self.head + radius)
        cells = []
        for i in range(lo, hi + 1):
            c = str(self.tape.get(i, 0))
            cells.append(f"[{c}]" if i == self.head else c)
        return "".join(cells)


@dataclass
class RunResult:
    halted: bool
    steps: int
    ones: int
    final: Config


def initial() -> Config:
    return Config(state=0, head=0, tape={}, steps=0)


def step(m: Machine, c: Config) -> bool:
    """Advance one step in place. Returns False if the machine halted (no change)."""
    t = m.get(c.state, c.read())
    if t is None or t.to == HALT:
        return False
    if t.write == 0:
        c.tape.pop(c.head, None)
    else:
        c.tape[c.head] = t.write
    c.head += t.move
    c.state = t.to
    c.steps += 1
    return True


def is_halting_transition(m: Machine, c: Config) -> bool:
    t = m.get(c.state, c.read())
    return t is None or t.to == HALT


def run(m: Machine, max_steps: int, c: Config | None = None) -> RunResult:
    """Run from the blank tape (or from ``c``) for at most ``max_steps`` steps.

    Note the bbchallenge convention: the halting *step* is counted, so the BB(4) champion reports 107 steps. Here ``steps`` counts executed transitions plus one for the final halting transition, matching that.
    """
    if c is None:
        c = initial()
    tape = c.tape
    table = m.table
    k = m.symbols
    state, head, n = c.state, c.head, c.steps
    limit = c.steps + max_steps
    halted = False
    while n < limit:
        t = table[state * k + tape.get(head, 0)]
        if t is None or t.to == HALT:
            halted = True
            n += 1  # count the halting step, as bbchallenge does
            break
        if t.write == 0:
            tape.pop(head, None)
        else:
            tape[head] = t.write
        head += t.move
        state = t.to
        n += 1
    c.state, c.head, c.steps = state, head, n
    return RunResult(halted=halted, steps=n, ones=c.ones(), final=c)


def trace(m: Machine, max_steps: int) -> Iterator[Config]:
    """Yield the configuration before each step, starting with the initial one."""
    c = initial()
    for _ in range(max_steps + 1):
        yield c
        if not step(m, c):
            return
