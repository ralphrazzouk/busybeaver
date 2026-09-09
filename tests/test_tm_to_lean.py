"""Exact generated Lean data checks; no Lean elaboration or Graphviz process."""

import re
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, all_problems
from bb.tm_to_lean import to_lean

VERIFIED = [("markov", "Markov", 156), ("brocard", "Brocard", 114), ("legendre", "Legendre", 129), ("oddperfect", "OddPerfect", 121)]


def _raw_table(text):
    match = re.search(r'def rawTable : String := "([^"]*)"', text)
    assert match is not None
    return match.group(1).split()


def _state_names(text):
    match = re.search(r'def stateNames : Array String :=\s*\("([^"]*)"\.splitOn " "\)\.toArray', text)
    assert match is not None
    return match.group(1).split()


def test_verified_two_symbol_placements_are_all_covered():
    actual = {(p.name, pl.states) for p in all_problems() for pl in p.placements if pl.status == "verified" and pl.symbols == 2}
    assert actual == {(problem, states) for problem, _, states in VERIFIED}


@pytest.mark.parametrize("problem,namespace,states", VERIFIED, ids=["Markov156", "Brocard114", "Legendre129", "OddPerfect121"])
def test_verified_lean_tables_match_committed_machines_exactly(problem, namespace, states):
    path = Path(ROOT) / "problems" / problem / "machines" / f"{problem}_tme.tm"
    machine = NqlMachine.load(str(path))
    committed = (Path(ROOT) / "lean/BBLadder" / namespace / f"Machine{states}.lean").read_text(encoding="utf-8")
    generated = to_lean(str(path), f"M{states}", multi=True, ns=f"BBLadder.{namespace}")
    assert generated == committed
    assert machine.states == states
    assert _state_names(committed) == machine.names
    expected = []
    for row in machine.table:
        for write, move, target in (row[:3], row[3:]):
            # Lean uses undefined transitions for HALT, unlike NQL's final write/move.
            expected.append("-" if target == -1 else f"{write}{'R' if move == 1 else 'L'}{target}")
    assert len(expected) == 2 * states
    assert _raw_table(committed) == expected
    assert committed.rstrip().endswith(f"end BBLadder.{namespace}.M{states}")


@pytest.mark.parametrize("multi", [False, True], ids=["two", "multi"])
@pytest.mark.parametrize("namespace", ["BBLadder.Markov", "Regression.Custom"])
def test_generator_uses_namespace_for_both_open_and_close(namespace, multi):
    text = to_lean("1RB---_0LA1RZ", "Sample", multi=multi, ns=namespace)
    assert f"namespace {namespace}.Sample\n" in text
    assert text.rstrip().endswith(f"end {namespace}.Sample")
    assert _raw_table(text) == ["1R1", "-", "0L0", "-"]
    assert _state_names(text) == ["A", "B"]
    assert "abbrev n : ℕ := 2" in text
    assert text.startswith("import BBLadder.Core.Multi\n" if multi else "import BBLadder.Core.Two\n")
    assert ("abbrev k : ℕ := 2" in text) is multi


@pytest.mark.parametrize("multi", [False, True], ids=["two", "multi"])
def test_generator_accepts_nql_files_without_external_tools(tmp_path, multi):
    path = tmp_path / "input.tm"
    path.write_text("entry = 1 R back 0 L HALT\nback = 0 L entry 1 R HALT\n", encoding="utf-8")
    text = to_lean(str(path), "Sample", multi=multi)
    assert _raw_table(text) == ["1R1", "-", "0L0", "-"]
    assert _state_names(text) == ["entry", "back"]
