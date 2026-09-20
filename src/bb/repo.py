"""Repository paths and per-problem metadata.

Every problem lives in ``problems/<name>/`` with a ``problem.yaml`` describing the statement, its logical form, the machines placed for it, and the checks that validate each machine. Everything else (LADDER.md, the check harness, the Lean generators) is driven from that file, so adding a problem means adding a directory and a yaml, not editing code.
"""

from __future__ import annotations

import os
from dataclasses import dataclass, field

import yaml

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROBLEMS = os.path.join(ROOT, "problems")
DATA = os.path.join(ROOT, "data")
SCRATCH = os.path.join(ROOT, "scratch")
ASSETS = os.path.join(ROOT, "assets")
NQL_COMPILER = os.path.join(ROOT, "resources", "metamath-turing-machines", "compiler", "nqlaconic.py")


@dataclass
class Rig:
    """A variant of the source with a known answer: `subs` are string replacements."""
    subs: dict[str, str]
    expect_halt: bool
    note: str = ""


@dataclass
class Placement:
    """One machine placed for the problem."""
    id: str
    states: int
    symbols: int
    method: str            # nql | assembled | hand
    status: str            # claimed | tested | verified
    source: str            # path relative to the problem dir
    machine: str           # path relative to the problem dir
    note: str = ""
    date: str = ""
    rigs: list[Rig] = field(default_factory=list)
    budget: int = 2_000_000_000   # native simulator: ~5 s


@dataclass
class Problem:
    name: str
    title: str
    statement: str
    form: str              # Π₁ or Σ₁
    halts_iff: str         # "false" or "true": machine halts iff statement is ...
    dir: str
    placements: list[Placement]
    notes: str = ""

    def best(self, symbols: int = 2) -> Placement | None:
        ps = [p for p in self.placements if p.symbols == symbols]
        return min(ps, key=lambda p: p.states) if ps else None

    def best_verified(self, symbols: int = 2) -> Placement | None:
        """The smallest machine-checked placement, or None; the paper's tables report these."""
        ps = [p for p in self.placements if p.symbols == symbols and p.status == "verified"]
        return min(ps, key=lambda p: p.states) if ps else None


def load_problem(name: str) -> Problem:
    d = os.path.join(PROBLEMS, name)
    with open(os.path.join(d, "problem.yaml"), encoding="utf-8") as f:
        y = yaml.safe_load(f)
    placements = []
    for p in y.get("placements", []):
        rigs = [Rig(subs=r["subs"], expect_halt=r["expect_halt"], note=r.get("note", "")) for r in p.get("rigs", [])]
        placements.append(Placement(
            id=p["id"], states=p["states"], symbols=p.get("symbols", 2), method=p["method"],
            status=p["status"], source=p.get("source", ""), machine=p.get("machine", ""),
            note=p.get("note", ""), date=str(p.get("date", "")), rigs=rigs,
            budget=p.get("budget", 2_000_000_000)))
    return Problem(name=name, title=y["title"], statement=y["statement"], form=y["form"],
                   halts_iff=y["halts_iff"], dir=d, placements=placements, notes=y.get("notes", ""))


def all_problems() -> list[Problem]:
    names = sorted(n for n in os.listdir(PROBLEMS) if os.path.exists(os.path.join(PROBLEMS, n, "problem.yaml")))
    return [load_problem(n) for n in names]
