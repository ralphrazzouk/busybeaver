"""Exact correspondence of Giuga83's Lean table to the frozen stored machine."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def test_giuga83_lean_table_matches_stored_machine():
    stored = ROOT / "problems/giuga/machines/giuga_hand.tm"
    lean = ROOT / "lean/BBRank/Giuga83/Machine83.lean"
    rows = [line.split() for line in stored.read_text().splitlines() if line.strip()]
    names = [row[0] for row in rows]
    assert len(names) == len(set(names)) == 83
    assert names[0] == "g0"
    index = {name: i for i, name in enumerate(names)}
    expected = []
    halts = []
    for row in rows:
        assert len(row) == 8 and row[1] == "="
        for symbol, base in enumerate((2, 5)):
            write, direction, target = row[base:base + 3]
            assert write in ("0", "1") and direction in ("L", "R")
            if target == "HALT":
                halts.append((row[0], symbol, write, direction))
                expected.append("-")
            else:
                expected.append(f"{write}{direction}{index[target]}")
    assert halts == [("DIV_ZERO", 0, "0", "R")]
    text = lean.read_text(encoding="utf-8")
    raw = re.search(r'def rawTable : String := "([^"]*)"', text)
    states = re.search(r'def stateNames : Array String :=\s*\("([^"]*)"\.splitOn " "\)', text)
    assert raw and states
    assert raw.group(1).split() == expected
    assert states.group(1).split() == names
    assert len(expected) == 166
