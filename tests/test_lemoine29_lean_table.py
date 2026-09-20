"""Exact correspondence of Lemoine29's Lean table to the stored 29-state machine problems/lemoine/machines/lemoine_next29.tm."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def test_lemoine29_lean_table_matches_stored_machine():
    stored = ROOT / "problems/lemoine/machines/lemoine_next29.tm"
    lean = ROOT / "lean/BBRank/Lemoine29/Machine29.lean"
    rows = [line.split() for line in stored.read_text().splitlines() if line.strip()]
    names = [row[0] for row in rows]
    assert len(names) == len(set(names)) == 29
    assert names[0] == "U2"
    assert "PR" not in names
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
    assert halts == [("F3", 0, "0", "R")]
    text = lean.read_text(encoding="utf-8")
    raw = re.search(r'def rawTable : String := "([^"]*)"', text)
    states = re.search(r'def stateNames : Array String :=\s*\("([^"]*)"\.splitOn " "\)', text)
    assert raw and states
    assert raw.group(1).split() == expected
    assert states.group(1).split() == names
    assert len(expected) == 58
    assert "abbrev n : ℕ := 29" in text
    assert "namespace BBRank.Lemoine29.M29" in text


def test_lemoine29_lean_state_abbrevs_match_stored_order():
    """The hand-written index abbreviations in Macros.lean follow the stored table's row order, and the symbolic `rows` mirror is checked against `machine` by `machine_rows`."""
    stored = ROOT / "problems/lemoine/machines/lemoine_next29.tm"
    macros = (ROOT / "lean/BBRank/Lemoine29/Macros.lean").read_text(encoding="utf-8")
    names = [line.split()[0] for line in stored.read_text().splitlines() if line.strip()]
    lean_name = {"g0": "G0", "comp": "COMP"}
    for i, name in enumerate(names):
        abbrev = lean_name.get(name, name.upper() if name.startswith("g") else name)
        assert re.search(rf"abbrev {abbrev} : State := {i}\b", macros), (name, i)
    assert "theorem machine_rows : ∀ q s, machine q s = rows q s := by native_decide" in macros
