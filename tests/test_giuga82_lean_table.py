"""Exact correspondence of Giuga82's Lean table to the frozen stored 82-state machine."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def _rows(path):
    rows = [line.split() for line in path.read_text().splitlines() if line.strip()]
    for row in rows:
        assert len(row) == 8 and row[1] == "="
    return rows


def test_giuga82_lean_table_matches_stored_machine():
    stored = ROOT / "problems/giuga/machines/giuga_next82.tm"
    lean = ROOT / "lean/BBRank/Giuga82/Machine82.lean"
    rows = _rows(stored)
    names = [row[0] for row in rows]
    assert len(names) == len(set(names)) == 82
    assert names[0] == "g0"
    index = {name: i for i, name in enumerate(names)}
    assert index["DIV_ZERO"] == 24
    expected = []
    halts = []
    for row in rows:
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
    assert len(expected) == 164
    assert "abbrev n : ℕ := 82" in text


def test_giuga82_is_giuga83_with_g1_merged_into_g9():
    """The 82 is the verified 83 with `g1 -> g9` (g9 keeps its 0-row, takes g1's 1-row) and a new `g0/0` boot row."""
    r83 = {row[0]: row for row in _rows(ROOT / "problems/giuga/machines/giuga_hand.tm")}
    r82 = {row[0]: row for row in _rows(ROOT / "problems/giuga/machines/giuga_next82.tm")}
    assert set(r83) - set(r82) == {"g1"}
    assert [n for n in r83 if n != "g1"] == list(r82)
    ren = lambda t: "g9" if t == "g1" else t
    for name, row in r82.items():
        old = r83[name]
        if name == "g0":
            assert row[2:5] == ["1", "R", "REJ_ERASE"]
            assert row[5:] == [old[5], old[6], ren(old[7])]
        elif name == "g9":
            assert row[2:5] == [old[2], old[3], ren(old[4])]
            g1 = r83["g1"]
            assert row[5:] == [g1[5], g1[6], ren(g1[7])]
        else:
            assert row[2:5] == [old[2], old[3], ren(old[4])]
            assert row[5:] == [old[5], old[6], ren(old[7])]


def test_giuga82_lean_boot_certificate_matches_simulation():
    """Boot.lean certifies 29 blank-tape steps to the clean `n = 2, d = 2` DIV entry; check that against the stored .tm."""
    rows = _rows(ROOT / "problems/giuga/machines/giuga_next82.tm")
    names = [row[0] for row in rows]
    table = {}
    for row in rows:
        for symbol, base in ((0, 2), (1, 5)):
            write, direction, target = row[base:base + 3]
            table[(row[0], symbol)] = (int(write), direction, target)
    tape = [0] * 24
    q, pos = "g0", 8
    for _ in range(29):
        write, direction, target = table[(q, tape[pos])]
        assert target != "HALT"
        assert q != "DIV"
        tape[pos] = write
        pos += 1 if direction == "R" else -1
        assert 0 < pos < 24
        q = target
    assert q == "DIV" and names.index(q) == 10
    assert pos == 7
    assert tape == [0] * 7 + [1, 1, 0, 0, 1] + [0] * 12
    text = (ROOT / "lean/BBRank/Giuga82/Boot.lean").read_text(encoding="utf-8")
    assert "private def bootTape : List Bit := zeros 7 ++ [1, 1, 0, 0, 1] ++ zeros 12" in text
    assert "lrun machine 29 (some (0, zeros 24, 8)) = some (10, bootTape, 7)" in text
