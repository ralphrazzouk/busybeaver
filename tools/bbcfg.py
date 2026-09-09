"""Per-problem configuration for the Lean-generation scripts.

Selected by the environment variable BBPROB (default `markov`). Each entry gives the machine file,
the Lean namespace/module names, and the register file layout. Register indices: the boot lays
down NREG registers; the program's registers are the rightmost ones, first-declared rightmost.
"""
import os

PROBLEMS = {
    "markov": dict(
        tm="problems/markov/machines/markov_tme.tm",
        problem="Markov", mname="M156", fname="F156", suffix="156",
        regs=["z", "d0", "d", "c", "e0", "g", "e", "hr", "f", "s"],   # declaration order
        nreg=202,
        record="R10",
        gap_min=51,       # |P| + z ≥ gap_min at the dispatch point (boot gap 51, +1 per DECNZ)
        safe="IPSafe",    # Markov keeps the depth-4 specific predicate
    ),
    "brocard": dict(
        tm="problems/brocard/machines/brocard_tme.tm",
        problem="Brocard", mname="M114", fname="F114", suffix="114",
        regs=["n", "f", "k", "r", "w", "fl", "s", "s2"],
        nreg=202,
        record="R8",
        gap_min=51,
        safe="IPSafeD DEPTH",
    ),
    "legendre": dict(
        tm="problems/legendre/machines/legendre_tme.tm",
        problem="Legendre", mname="M129", fname="F129", suffix="129",
        regs=["n", "p", "cnt", "fnd", "d", "c", "r", "fl", "s"],
        nreg=202,
        record="R9",
        gap_min=51,
        safe="IPSafeD DEPTH",
    ),
    "oddperfect": dict(
        tm="problems/oddperfect/machines/oddperfect_tme.tm",
        problem="OddPerfect", mname="M121", fname="F121", suffix="121",
        regs=["n", "sm", "d", "c", "r", "fl", "s"],
        nreg=202,
        record="R7",
        gap_min=51,
        safe="IPSafeD DEPTH",
    ),
}

C = PROBLEMS[os.environ.get("BBPROB", "markov")]
NREG = C["nreg"]
REGS = C["regs"]
# index -> field name: first-declared register is rightmost (index NREG-1)
IDX = {NREG - 1 - i: r for i, r in enumerate(REGS)}
FIELD = IDX
FIRST = NREG - len(REGS)     # index of the last-declared register (leftmost of the program's)
RECORD = C["record"]
NS = f"BBLadder.{C['problem']}"
FNS = f"{NS}.{C['fname']}"
SUFFIX = C["suffix"]
LEAN_DIR = f"lean/BBLadder/{C['problem']}"
JSON = lambda base: f"lean/{base}{SUFFIX}.json"
SAFE = C["safe"]
