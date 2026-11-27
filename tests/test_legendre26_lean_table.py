"""Exact correspondence of Legendre26's Lean development to the stored 26-state candidate table.

No Lean elaboration: the checks parse `Machine26.lean` (generated table), `Macros.lean` (the hand-written symbolic `rows`) and `Boot.lean` (the 64-step boot certificate) and compare them with `legendre_next26.tm` and, under the design's renaming, with the verified `legendre_hand29.tm`.
"""
import re
from pathlib import Path

from bb.tm_to_lean import to_lean

ROOT = Path(__file__).resolve().parents[1]
STORED = ROOT / "problems/legendre/machines/legendre_next26.tm"
STORED29 = ROOT / "problems/legendre/machines/legendre_hand29.tm"
LEAN_DIR = ROOT / "lean/BBRank/Legendre26"

# The 26 is the 29 with g1 -> g9, g2 -> H6, H5 -> g19 (problems/oppermann/DESIGN_next.md).
RENAME = {"g1": "g9", "g2": "H6", "H5": "g19"}


def _rows(path):
    rows = [line.split() for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    table = {}
    for row in rows:
        assert len(row) == 8 and row[1] == "=", row
        for symbol, base in enumerate((2, 5)):
            write, direction, target = row[base:base + 3]
            assert write in ("0", "1") and direction in ("L", "R")
            table[(row[0], symbol)] = (write, direction, target)
    return [row[0] for row in rows], table


def _raw_table(text):
    match = re.search(r'def rawTable : String := "([^"]*)"', text)
    assert match is not None
    return match.group(1).split()


def _state_names(text):
    match = re.search(r'def stateNames : Array String :=\s*\("([^"]*)"\.splitOn " "\)\.toArray', text)
    assert match is not None
    return match.group(1).split()


def test_legendre26_lean_table_matches_stored_machine():
    names, table = _rows(STORED)
    assert len(names) == len(set(names)) == 26
    assert names[0] == "g18"
    index = {name: i for i, name in enumerate(names)}
    expected = []
    halts = []
    for name in names:
        for symbol in (0, 1):
            write, direction, target = table[(name, symbol)]
            if target == "HALT":
                halts.append((name, symbol, write, direction))
                expected.append("-")
            else:
                expected.append(f"{write}{direction}{index[target]}")
    assert halts == [("Y", 0, "0", "R")]
    committed = (LEAN_DIR / "Machine26.lean").read_text(encoding="utf-8")
    assert _raw_table(committed) == expected
    assert _state_names(committed) == names
    assert len(expected) == 52
    assert "abbrev n : ℕ := 26" in committed
    assert committed.rstrip().endswith("end BBRank.Legendre26.M26")


def test_legendre26_generator_reproduces_committed_file():
    committed = (LEAN_DIR / "Machine26.lean").read_text(encoding="utf-8")
    generated = to_lean(str(STORED), "M26", multi=True, ns="BBRank.Legendre26", kernel=True)
    assert generated == committed


def test_legendre26_macros_rows_match_stored_machine():
    names, table = _rows(STORED)
    index = {name: i for i, name in enumerate(names)}
    text = (LEAN_DIR / "Macros.lean").read_text(encoding="utf-8")
    body = re.search(r"def rows .*?\n(.*?)\n  if s = 0 then p\.1 else p\.2", text, re.S)
    assert body is not None
    arm = re.compile(r"\| (\d+|_) => \((none|tr (\d+) \.(left|right) (\d)), (none|tr (\d+) \.(left|right) (\d))\)")
    arms = arm.findall(body.group(1))
    assert len(arms) == 26
    seen = []
    for i, (pat, e0, q0, d0, w0, e1, q1, d1, w1) in enumerate(arms):
        q = 25 if pat == "_" else int(pat)
        assert q == i
        seen.append(q)
        for symbol, entry, target, direction, write in ((0, e0, q0, d0, w0), (1, e1, q1, d1, w1)):
            sw, sd, st = table[(names[q], symbol)]
            if entry == "none":
                assert st == "HALT"
            else:
                assert st != "HALT"
                assert (int(target), direction, write) == (index[st], {"L": "left", "R": "right"}[sd], sw)
    assert seen == list(range(26))
    assert re.search(r"machine q s = none ↔ q = 17 ∧ s = 0", text)
    assert names[17] == "Y"


def test_legendre26_is_the_29_under_the_design_renaming_except_the_boot_row():
    names26, table26 = _rows(STORED)
    names29, table29 = _rows(STORED29)
    assert set(names26) == set(names29) - set(RENAME)
    rename = lambda t: RENAME.get(t, t)
    for (name, symbol), (write, direction, target) in table29.items():
        if name in RENAME:
            continue
        if (name, symbol) == ("g0", 0):
            assert table26[(name, symbol)] == ("0", "L", "H9")
            continue
        if (name, symbol) in (("g9", 1), ("H6", 1)):
            continue  # the 29's dead halves (g9/1 was its boot row), replaced by g1/1 and g2/1 below
        assert table26[(name, symbol)] == (write, direction, rename(target)), (name, symbol)
    # The merged rows are the 29's live half of each pair.
    assert table26[("g9", 1)] == tuple(map(rename, table29[("g1", 1)]))
    assert table26[("H6", 1)] == tuple(map(rename, table29[("g2", 1)]))
    assert table26[("g19", 0)] == tuple(map(rename, table29[("H5", 0)]))
    assert table26[("g19", 1)] == tuple(map(rename, table29[("H5", 1)]))


def _simulate(table, start, steps):
    tape, pos, state = {}, 0, start
    lo = hi = 0
    for _ in range(steps):
        write, direction, target = table[(state, tape.get(pos, 0))]
        assert target != "HALT"
        tape[pos] = int(write)
        pos += 1 if direction == "R" else -1
        lo, hi = min(lo, pos), max(hi, pos)
        state = target
    return state, tape, pos, lo, hi


def test_legendre26_boot_certificate_targets_the_n2_interval():
    names, table = _rows(STORED)
    index = {name: i for i, name in enumerate(names)}
    text = (LEAN_DIR / "Boot.lean").read_text(encoding="utf-8")
    cert = re.search(r"lrun machine (\d+) \(some \((\d+), zeros (\d+), (\d+)\)\) = some \((\d+), bootTape, (\d+)\)", text)
    assert cert is not None
    steps, q0, width, i0, q1, i1 = map(int, cert.groups())
    boot = re.search(r"bootTape : List Bit := zeros (\d+) \+\+ \[([01, ]+)\] \+\+ zeros (\d+)", text)
    assert boot is not None
    left, middle, right = int(boot.group(1)), [int(c) for c in boot.group(2).split(",")], int(boot.group(3))
    lean_tape = [0] * left + middle + [0] * right
    assert steps == 64 and names[q0] == "g18" and names[q1] == "g0" and len(lean_tape) == width
    state, tape, pos, lo, hi = _simulate(table, "g18", steps)
    assert state == "g0" and pos == 0
    assert 0 < i0 + lo and i0 + hi < width, "the list-level run must stay strictly inside the list"
    assert i1 == i0 + pos
    assert [tape.get(i0_rel - i0, 0) for i0_rel in range(width)] == lean_tape
    cells = "".join(str(tape.get(i, 0)) for i in range(lo, hi + 1))
    assert cells.strip("0") == "1110111101111"  # 1^3 0 1^4 0 1^4 : candCfg 3 4 4 = intervalCfg 2
    assert "candCfg 3 4 4" in text
    assert index["g0"] == 1 and "cfg 1 (0 :: 1 :: 1 :: 1 :: zeros" in text
