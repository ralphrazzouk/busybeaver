"""Exact correspondence of Oppermann28's Lean development to the frozen stored 28-state candidate.

Checks the generated table (`Machine28.lean`), the hand-written symbolic `rows` in `Macros.lean`, the merge `g1 -> g9` and boot rows against the verified 29-state table, and the 57-step boot certificate of `Boot.lean` by direct simulation on the list representation used by `Framework.lrun`.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
STORED = ROOT / "problems/oppermann/machines/oppermann_next28.tm"
STORED29 = ROOT / "problems/oppermann/machines/oppermann_hand29.tm"
LEAN_DIR = ROOT / "lean/BBRank/Oppermann28"
MODULES = ["Machine28", "Macros", "Tape", "Pointer", "Trial", "Prime", "Outer", "Statement",
           "Search", "Boot", "Halts", "Check"]


def _read_tm(path):
    rows = [line.split() for line in path.read_text().splitlines() if line.strip()]
    table = {}
    for row in rows:
        assert len(row) == 8 and row[1] == "="
        for symbol, base in enumerate((2, 5)):
            write, direction, target = row[base:base + 3]
            assert write in ("0", "1") and direction in ("L", "R")
            table[(row[0], symbol)] = (int(write), direction, target)
    return [row[0] for row in rows], table


def test_oppermann28_lean_table_matches_stored_machine():
    names, table = _read_tm(STORED)
    assert len(names) == len(set(names)) == 28
    assert names[0] == "g18"
    assert "g1" not in names and "HALT" not in names
    index = {name: i for i, name in enumerate(names)}
    expected = []
    for name in names:
        for symbol in (0, 1):
            write, direction, target = table[(name, symbol)]
            expected.append("-" if target == "HALT" else f"{write}{direction}{index[target]}")
    assert expected.count("-") == 1 and expected[2 * index["Y"]] == "-"
    text = (LEAN_DIR / "Machine28.lean").read_text(encoding="utf-8")
    raw = re.search(r'def rawTable : String := "([^"]*)"', text)
    states = re.search(r'def stateNames : Array String :=\s*\("([^"]*)"\.splitOn " "\)', text)
    assert raw and states
    assert raw.group(1).split() == expected
    assert states.group(1).split() == names
    assert len(expected) == 56
    assert "abbrev n : ℕ := 28" in text and "namespace BBRank.Oppermann28.M28" in text


def test_oppermann28_macros_rows_match_stored_machine():
    names, table = _read_tm(STORED)
    index = {name: i for i, name in enumerate(names)}
    text = (LEAN_DIR / "Macros.lean").read_text(encoding="utf-8")
    abbrevs = dict(re.findall(r"^abbrev (\w+) : State := (\d+)$", text, re.M))
    assert "G1" not in abbrevs
    expected_abbrevs = {}
    for name, i in index.items():
        key = name.upper() if name.startswith("g") or name == "comp" else name
        expected_abbrevs[key] = str(i)
    assert abbrevs == expected_abbrevs
    entry = r"(?:none|tr (\d+) \.(left|right) ([01]))"
    rows = re.findall(r"^\s*\| (\d+|_) => \(" + entry + ", " + entry + r"\)", text, re.M)
    assert len(rows) == 28
    for pos, row in enumerate(rows):
        q = 27 if row[0] == "_" else int(row[0])
        assert q == pos
        name = names[q]
        for symbol, (t, d, w) in enumerate((row[1:4], row[4:7])):
            write, direction, target = table[(name, symbol)]
            if target == "HALT":
                assert (t, d, w) == ("", "", "")
            else:
                assert (int(t), d, int(w)) == (index[target], "left" if direction == "L" else "right", write)
    assert "theorem machine_rows : ∀ q s, machine q s = rows q s := by native_decide" in text


def test_oppermann28_is_the_29_with_g1_merged_into_g9_plus_boot_rows():
    names28, t28 = _read_tm(STORED)
    names29, t29 = _read_tm(STORED29)
    rename = {"g1": "g9"}
    assert set(names29) - set(names28) == {"g1"}
    assert set(names28) - set(names29) == set()
    boot_rows = {("g0", 0): (0, "L", "g5"), ("g2", 0): (0, "L", "H3")}
    for (name, symbol), row in t28.items():
        if (name, symbol) in boot_rows:
            assert row == boot_rows[(name, symbol)]
            continue
        src = ("g1", symbol) if (name, symbol) == ("g9", 1) else (name, symbol)
        w, d, target = t29[src]
        assert row == (w, d, rename.get(target, target))
    assert t29[("g9", 1)][2] == "g18" and t29[("g0", 0)] == (0, "L", "g5")


def _lrun(table, names, start, tape, pos, steps):
    q = start
    lo = hi = pos
    for _ in range(steps):
        assert 0 < pos < len(tape)
        write, direction, target = table[(q, tape[pos])]
        assert target != "HALT"
        tape[pos] = write
        pos += 1 if direction == "R" else -1
        q = target
        lo, hi = min(lo, pos), max(lo, pos)
    return q, tape, pos, lo, hi


def test_oppermann28_boot_certificate():
    names, table = _read_tm(STORED)
    boot = (LEAN_DIR / "Boot.lean").read_text(encoding="utf-8")
    m = re.search(r"private def bootTape : List Bit := zeros (\d+) \+\+ \[([01, ]+)\] \+\+ zeros (\d+)", boot)
    assert m
    boot_tape = [0] * int(m.group(1)) + [int(c) for c in m.group(2).split(", ")] + [0] * int(m.group(3))
    cert = re.search(r"lrun machine (\d+) \(some \(G18, zeros (\d+), (\d+)\)\) = some \(G0, bootTape, (\d+)\)", boot)
    assert cert
    steps, width, start, end = map(int, cert.groups())
    assert steps == 57
    q, tape, pos, lo, hi = _lrun(table, names, "g18", [0] * width, start, steps)
    assert (q, tape, pos) == ("g0", boot_tape, end)
    assert 0 < lo and hi < width
    # candCfg 4 4 1: `1^4 0 [1^4 0 1]` with the head on the first cell of m = 4
    left, right = tape[:pos][::-1], tape[pos:]
    assert left[:5] == [0, 1, 1, 1, 1] and set(left[5:]) <= {0}
    assert right[:6] == [1, 1, 1, 1, 0, 1] and set(right[6:]) <= {0}
    assert "steps machine 57 (some (Multi.init (by decide : 0 < 28))) = some (candCfg 4 4 1)" in boot
    # no candidate is tested before the join: every `g0` before step 57 reads 0 (the boot row `g0/0`)
    q, pos, tape = "g18", start, [0] * width
    boot_row_hits = []
    for step in range(1, steps):
        write, direction, target = table[(q, tape[pos])]
        tape[pos] = write
        pos += 1 if direction == "R" else -1
        q = target
        if q in ("g0", "g2") and tape[pos] == 0:
            boot_row_hits.append((step, q))
        assert not (q == "g0" and tape[pos] == 1), step
    assert boot_row_hits == [(2, "g2"), (23, "g0")]


def test_oppermann28_modules_present_without_sorry():
    for module in MODULES:
        if module == "Statement":
            assert not (LEAN_DIR / "Statement.lean").exists()
            search = (LEAN_DIR / "Search.lean").read_text(encoding="utf-8")
            assert "import BBRank.Oppermann29.Statement" in search
            continue
        text = (LEAN_DIR / f"{module}.lean").read_text(encoding="utf-8")
        assert "sorry" not in text, module
        assert "axiom " not in text, module
    halts = (LEAN_DIR / "Halts.lean").read_text(encoding="utf-8")
    assert "Multi.Halts M28.machine (by decide : 0 < 28) ↔ ¬ OppermannConjecture" in halts
    assert "theorem nonhalts_iff_oppermann" in halts
    prime = (LEAN_DIR / "Prime.lean").read_text(encoding="utf-8")
    assert "(hn : 3 ≤ n) (hp : Nat.Prime n)" in prime
    assert "(hn : 2 ≤ n) (hp : ¬ Nat.Prime n)" in prime
    assert "G1" not in prime
