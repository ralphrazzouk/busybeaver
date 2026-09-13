"""Executable binary-tape experiment for the Markov shrinking-difference scan, NOT a complete Markov machine or a rank bound.

The kernel implements: test g=0; subtract e; test g=0; replace e by e-2; repeat. Entry tape is 1^g 0 1^e with head immediately left of the separator. Subtraction consumes g from its blank end while a travelling hole visits and restores e. Exits are separate ports, not proved-unreachable transitions: HIT for exact zero, MISS for underflow, EXHAUSTED when the positive stride runs out. Whole-search initialization, the outer x/z loops, and hit counting are deliberately outside the transition table.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from bb.tm import Config, Machine, Transition, run as machine_run
from bb import native


# Each row contains (write, movement, target) on 0 followed by the same on 1.
ROWS = {
    "check": ((0, -1, "HIT"), (1, 1, "enter")),
    "enter": ((0, 1, "unit"), (1, 1, "INVALID")),
    "unit": ((0, -1, "end_left"), (0, -1, "left_e")),
    "left_e": ((0, -1, "test_g"), (1, -1, "left_e")),
    "test_g": ((0, -1, "MISS"), (1, -1, "left_g")),
    "left_g": ((0, 1, "erase_g"), (1, -1, "left_g")),
    "erase_g": ((0, 1, "INVALID"), (0, 1, "right_g")),
    "right_g": ((0, 1, "refill"), (1, 1, "right_g")),
    "refill": ((1, 1, "unit"), (1, 1, "refill")),
    "end_left": ((0, -1, "end_g"), (1, -1, "end_left")),
    "end_g": ((0, -1, "HIT"), (1, 1, "end_enter")),
    "end_enter": ((0, 1, "end_right"), (1, 1, "INVALID")),
    "end_right": ((0, -1, "trim_one"), (1, 1, "end_right")),
    "trim_one": ((0, -1, "EXHAUSTED"), (0, -1, "trim_two")),
    "trim_two": ((0, -1, "EXHAUSTED"), (0, -1, "trim_check")),
    "trim_check": ((0, -1, "EXHAUSTED"), (1, -1, "return_e")),
    "return_e": ((0, -1, "check"), (1, -1, "return_e")),
}
PORTS = ("HIT", "MISS", "EXHAUSTED", "INVALID")
NAMES = tuple(ROWS) + PORTS
INDEX = {q: i for i, q in enumerate(NAMES)}
MACHINE = Machine(len(NAMES), 2, tuple(
    Transition(w, d, INDEX[target])
    for row in ROWS.values() for w, d, target in row
) + (None,) * (2 * len(PORTS)))


@dataclass
class Result:
    port: str
    steps: int
    tape: dict[int, int]
    head: int
    boundaries: list[tuple[int, int]]


def seed(g: int, e: int, offset: int = 0) -> dict[int, int]:
    if g < 0 or e < 1:
        raise ValueError("requires g >= 0 and e >= 1")
    return {p + offset: 1 for p in (*range(-g, 0), *range(1, e + 1))}


def decode(tape: dict[int, int], offset: int = 0) -> tuple[int, int]:
    """Strict boundary assertion: exactly two solid unary regions and no other nonblank cells."""
    g = sum(1 for p, s in tape.items() if s and p < offset)
    e = sum(1 for p, s in tape.items() if s and p > offset)
    expected = {p + offset: 1 for p in (*range(-g, 0), *range(1, e + 1))}
    if tape != expected:
        raise AssertionError("noncanonical tape at scan boundary")
    return g, e


def scan(g: int, e: int, limit: int = 2_000_000, offset: int = 0) -> Result:
    """Execute only binary writes/moves/state lookups; the decoder observes but does not control the machine."""
    tape = seed(g, e, offset)
    q, head, steps = "check", offset - 1, 0
    boundaries = []
    while q in ROWS and steps < limit:
        if q == "check":
            if head != offset - 1:
                raise AssertionError("wrong head position at scan boundary")
            boundaries.append(decode(tape, offset))
        w, move, target = ROWS[q][tape.get(head, 0)]
        if w:
            tape[head] = w
        else:
            tape.pop(head, None)
        head += move
        q = target
        steps += 1
    if q in ROWS:
        raise TimeoutError(f"scan({g}, {e}) exceeded {limit} transitions at {q}")
    return Result(q, steps, tape, head, boundaries)


def oracle(g: int, e: int) -> tuple[str, list[tuple[int, int]]]:
    boundaries = []
    while True:
        boundaries.append((g, e))
        if g == 0:
            return "HIT", boundaries
        if g < e:
            return "MISS", boundaries
        g -= e
        if g == 0:
            return "HIT", boundaries
        e -= 2
        if e <= 0:
            return "EXHAUSTED", boundaries


def compare(g: int, e: int, limit: int = 2_000_000, independent: bool = False) -> Result:
    result = scan(g, e, limit)
    expected, boundaries = oracle(g, e)
    if (result.port, result.boundaries) != (expected, boundaries):
        raise AssertionError((g, e, result.port, expected, result.boundaries, boundaries))
    if independent:
        replay = machine_run(MACHINE, limit + 1, Config(INDEX["check"], -1, seed(g, e), 0))
        actual = (replay.halted, NAMES[replay.final.state], replay.steps, replay.final.tape, replay.final.head)
        wanted = (True, result.port, result.steps + 1, result.tape, result.head)
        if actual != wanted:
            raise AssertionError((g, e, actual, wanted))
    return result


def markov_pairs(z: int, limit: int = 2_000_000) -> tuple[list[tuple[int, int]], int, int]:
    """Python supplies x-loop seeds. Every y-scan uses the binary table; this is explicitly NOT a blank-tape search."""
    if z < 2:
        raise ValueError("requires z >= 2")
    x, g, c = 1, (z - 1) * (z - 2), 3 * z - 3
    pairs, steps, scans = [], 0, 0
    while True:
        result = compare(g, 3 * x * z - 3, limit)
        steps += result.steps
        scans += 1
        if result.port == "HIT":
            # HIT can occur before the first subtraction or just after the last one.
            y = len(result.boundaries) + (result.boundaries[-1][0] != 0)
            if not (1 <= x <= z and 1 <= y <= z and x*x + y*y + z*z == 3*x*y*z):
                raise AssertionError((z, x, y, "spurious hit"))
            pairs.append((x, y))
        elif result.port != "MISS":
            raise AssertionError((z, x, result.port))
        if g < c:
            return pairs, steps, scans
        g -= c
        c -= 2
        x += 1


def rig_text(g: int, e: int) -> str:
    """Finite-input test rig for tmrun, including ALL seed-writing states. This is not a blank-tape Markov machine."""
    seed(g, e)
    bits = [1] * g + [0] + [1] * e
    lines = []
    for i, bit in enumerate(bits):
        target = f"boot_{i + 1}" if i + 1 < len(bits) else "boot_back"
        direction = "R" if i + 1 < len(bits) else "L"
        lines.append(f"boot_{i} = {bit} {direction} {target} {bit} {direction} {target}")
    lines.append("boot_back = 0 L check 1 L boot_back")
    for name, row in ROWS.items():
        tokens = [str(value) for w, d, target in row for value in (w, "R" if d == 1 else "L", target)]
        lines.append(f"{name} = " + " ".join(tokens))
    # Distinct final head positions identify the three legitimate ports. Invalid control flow cannot halt successfully.
    lines.extend(["HIT = 0 R HALT 1 R HALT", "MISS = 0 L HALT 1 L HALT",
                  "EXHAUSTED = 0 R HALT 1 R HALT", "INVALID = 0 R INVALID 1 R INVALID"])
    return "\n".join(lines) + "\n"


def compare_native(g: int, e: int, directory: Path) -> tuple[str, int]:
    """Check the native runner's final tape and exit against arithmetic; unlike scan(), this does not observe intermediate boundaries."""
    if native.native_path() is None:
        raise RuntimeError("native experiment requires tmrun; refusing a slow Python fallback")
    path = directory / "scan_input.tm"
    path.write_text(rig_text(g, e), encoding="utf-8")
    budget = 8 * (g + e + 10) ** 2
    halted, steps, tape, head = native.run(str(path), budget, timeout=30)
    if not halted:
        raise TimeoutError(f"native scan({g}, {e}) did not finish within {budget} transitions")
    # All positions are translated by g by the rig's finite seed writer.
    actual = {g - 1: "HIT", g - 3: "MISS", g: "EXHAUSTED"}.get(head, "INVALID")
    expected, boundaries = oracle(g, e)
    last_g, last_e = boundaries[-1]
    if expected == "HIT":
        final = {g + i: 1 for i in range(1, last_e + 1)}
    elif expected == "MISS":
        final = {g + i: 1 for i in range(1, last_e + 1) if i != last_g + 1}
    else:
        final = {g + i: 1 for i in range(-(last_g - last_e), 0)}
    if actual != expected or tape != final:
        raise AssertionError((g, e, actual, expected, "native exit/tape mismatch"))
    return actual, steps - (g + 2 * e + 1) - 1


def native_rounds(rounds: list[int]) -> dict:
    """Native tape scans for selected rounds, with Python outer loops and finite input writers explicitly excluded from any bound claim."""
    checked, steps, scans = {}, 0, 0
    with tempfile.TemporaryDirectory(prefix="markov-tape-") as directory:
        for z in rounds:
            if z < 2:
                raise ValueError("requires z >= 2")
            x, g, c, pairs = 1, (z - 1) * (z - 2), 3 * z - 3, []
            while True:
                port, nsteps = compare_native(g, 3 * x * z - 3, Path(directory))
                steps += nsteps
                scans += 1
                if port == "HIT":
                    _, boundaries = oracle(g, 3 * x * z - 3)
                    y = len(boundaries) + (boundaries[-1][0] != 0)
                    pairs.append((x, y))
                elif port != "MISS":
                    raise AssertionError((z, x, port))
                if g < c:
                    break
                g -= c
                c -= 2
                x += 1
            if sorted(pairs) != brute_pairs(z):
                raise AssertionError((z, pairs, brute_pairs(z)))
            checked[z] = pairs
    return {"scope": "native seeded y-scans; NOT a complete Markov machine", "rounds": checked,
            "scans": scans, "kernel_transitions": steps}


def brute_pairs(z: int) -> list[tuple[int, int]]:
    return [(x, y) for x in range(1, z + 1) for y in range(1, z + 1)
            if x*x + y*y + z*z == 3*x*y*z]


def experiment(z_max: int, grid_g: int, grid_e: int, limit: int) -> dict:
    ports = {q: 0 for q in PORTS}
    grid_steps = 0
    for g in range(grid_g + 1):
        for e in range(1, grid_e + 1):
            result = compare(g, e, limit, independent=True)
            ports[result.port] += 1
            grid_steps += result.steps
    hits, steps, scans = {}, 0, 0
    for z in range(2, z_max + 1):
        actual, nsteps, nscans = markov_pairs(z, limit)
        if sorted(actual) != brute_pairs(z):
            raise AssertionError((z, actual, brute_pairs(z)))
        steps += nsteps
        scans += nscans
        if actual:
            hits[z] = actual
    return {
        "scope": "binary-tape y-scan kernel; outer loops and hit counting remain Python",
        "working_states": len(ROWS),
        "test_exit_ports": len(PORTS),
        "grid_cases": (grid_g + 1) * grid_e,
        "grid_steps": grid_steps,
        "ports": ports,
        "markov_z_range": [2, z_max],
        "markov_scans": scans,
        "markov_tape_steps": steps,
        "ordered_hits": hits,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--z-max", type=int, default=40)
    parser.add_argument("--grid-g", type=int, default=80)
    parser.add_argument("--grid-e", type=int, default=24)
    parser.add_argument("--limit", type=int, default=5_000_000)
    parser.add_argument("--native-rounds", type=int, nargs="+", help="check selected rounds using finite-input rigs on tmrun")
    args = parser.parse_args()
    report = (native_rounds(args.native_rounds) if args.native_rounds else
              experiment(args.z_max, args.grid_g, args.grid_e, args.limit))
    print(json.dumps(report, indent=2))
