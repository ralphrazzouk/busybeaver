"""Exact generated Lean data checks; no Lean elaboration or Graphviz process."""

import re
from pathlib import Path

import pytest

from bb.nqltm import NqlMachine
from bb.repo import ROOT, all_problems
from bb.tm_to_lean import to_lean

VERIFIED = [
    ("markov", "Markov", "markov_tme.tm", "Markov", 156),
    ("markov", "Markov140", "markov140_tme.tm", "Markov140", 140),
    ("markov", "Markov65", "markov_hand65.tm", "Markov65", 65),
    ("brocard", "Brocard", "brocard_tme.tm", "Brocard", 114),
    ("brocard", "Brocard98", "brocard98_tme.tm", "Brocard98", 98),
    ("legendre", "Legendre", "legendre_tme.tm", "Legendre", 129),
    ("legendre", "Legendre97", "legendre97_tme.tm", "Legendre97", 97),
    ("oddperfect", "OddPerfect", "oddperfect_tme.tm", "OddPerfect", 121),
    ("oddperfect", "OddPerfect116", "oddperfect116_tme.tm", "OddPerfect116", 116),
    ("oddperfect", "OddPerfect96", "oddperfect96_tme.tm", "OddPerfect96", 96),
    ("weak_collatz", "WeakCollatz", "weak_collatz101_tme.tm", "WeakCollatz", 101),
    ("legendre", "Legendre29", "legendre_hand29.tm", "Legendre29", 29),
    ("oddperfect", "OddPerfect43", "oddperfect_hand43.tm", "OddPerfect43", 43),
    ("oddperfect", "OddPerfect34", "oddperfect_hand34.tm", "OddPerfect34", 34),
    ("oddperfect", "OddPerfect30", "oddperfect_hand30.tm", "OddPerfect30", 30),
    ("oddperfect", "OddPerfect29", "oddperfect_hand29.tm", "OddPerfect29", 29),
    ("brocard", "Brocard51", "brocard_hand51.tm", "Brocard51", 51),
    ("weak_collatz", "WeakCollatz51", "weak_collatz_hand51.tm", "WeakCollatz51", 51),
    ("weak_collatz", "WeakCollatz43", "weak_collatz_hand43.tm", "WeakCollatz43", 43),
    ("oppermann", "Oppermann29", "oppermann_hand29.tm", "Oppermann29", 29),
    ("lemoine", "Lemoine31", "lemoine_hand31.tm", "Lemoine31", 31),
    ("giuga", "Giuga83", "giuga_hand.tm", "Giuga83", 83),
    ("zaremba", "Zaremba76", "zaremba_hand.tm", "Zaremba76", 76),
    ("legendre", "Legendre26", "legendre_next26.tm", "Legendre26", 26),
    ("oppermann", "Oppermann28", "oppermann_next28.tm", "Oppermann28", 28),
    ("lemoine", "Lemoine29", "lemoine_next29.tm", "Lemoine29", 29),
    ("giuga", "Giuga82", "giuga_next82.tm", "Giuga82", 82),
    ("quasiperfect", "Quasiperfect30", "quasiperfect_hand30.tm", "Quasiperfect30", 30),
    ("almost_perfect", "AlmostPerfect30", "almost_perfect_hand30.tm", "AlmostPerfect30", 30),
    ("goldbach_other", "GoldbachOther42", "goldbach_other_hand42.tm", "GoldbachOther42", 42),
    ("odd_multiperfect", "OddMultiperfect31", "odd_multiperfect_hand31.tm", "OddMultiperfect31", 31),
]


# The current endpoints prove their finite table facts in the kernel (decide!), so their trust base has no Lean.ofReduceBool; predecessors keep native_decide.
KERNEL = {"Legendre26", "Oppermann28", "OddPerfect29", "Quasiperfect30", "AlmostPerfect30", "Lemoine29", "WeakCollatz43", "Brocard51", "Markov65", "Zaremba76", "Giuga82", "GoldbachOther42", "OddMultiperfect31"}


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
    assert actual == {(problem, states) for problem, _, _, _, states in VERIFIED}


@pytest.mark.parametrize("problem,namespace,machine_file,lean_dir,states", VERIFIED, ids=["Markov156", "Markov140", "Markov65", "Brocard114", "Brocard98", "Legendre129", "Legendre97", "OddPerfect121", "OddPerfect116", "OddPerfect96", "WeakCollatz101", "Legendre29", "OddPerfect43", "OddPerfect34", "OddPerfect30", "OddPerfect29", "Brocard51", "WeakCollatz51", "WeakCollatz43", "Oppermann29", "Lemoine31", "Giuga83", "Zaremba76", "Legendre26", "Oppermann28", "Lemoine29", "Giuga82", "Quasiperfect30", "AlmostPerfect30", "GoldbachOther42", "OddMultiperfect31"])
def test_verified_lean_tables_match_committed_machines_exactly(problem, namespace, machine_file, lean_dir, states):
    path = Path(ROOT) / "problems" / problem / "machines" / machine_file
    machine = NqlMachine.load(str(path))
    committed = (Path(ROOT) / "lean/BBRank" / lean_dir / f"Machine{states}.lean").read_text(encoding="utf-8")
    generated = to_lean(str(path), f"M{states}", multi=True, ns=f"BBRank.{namespace}", kernel=namespace in KERNEL)
    if namespace in ("Giuga83", "Zaremba76", "Giuga82"):
        # Its local generator adds a stateNames_size theorem and a HALT-convention notice.
        # Compare all table data with the shared independent generator, not those wrappers.
        assert _raw_table(generated) == _raw_table(committed)
        assert _state_names(generated) == _state_names(committed)
    else:
        assert generated == committed
    assert machine.states == states
    assert ("native_decide" in committed) == (namespace not in KERNEL)
    assert _state_names(committed) == machine.names
    expected = []
    for row in machine.table:
        for write, move, target in (row[:3], row[3:]):
            # Lean uses undefined transitions for HALT, unlike NQL's final write/move.
            expected.append("-" if target == -1 else f"{write}{'R' if move == 1 else 'L'}{target}")
    assert len(expected) == 2 * states
    assert _raw_table(committed) == expected
    assert committed.rstrip().endswith(f"end BBRank.{namespace}.M{states}")


@pytest.mark.parametrize("multi", [False, True], ids=["two", "multi"])
@pytest.mark.parametrize("namespace", ["BBRank.Markov", "Regression.Custom"])
def test_generator_uses_namespace_for_both_open_and_close(namespace, multi):
    text = to_lean("1RB---_0LA1RZ", "Sample", multi=multi, ns=namespace)
    assert f"namespace {namespace}.Sample\n" in text
    assert text.rstrip().endswith(f"end {namespace}.Sample")
    assert _raw_table(text) == ["1R1", "-", "0L0", "-"]
    assert _state_names(text) == ["A", "B"]
    assert "abbrev n : ℕ := 2" in text
    assert text.startswith("import BBRank.Core.Multi\n" if multi else "import BBRank.Core.Two\n")
    assert ("abbrev k : ℕ := 2" in text) is multi


@pytest.mark.parametrize("multi", [False, True], ids=["two", "multi"])
def test_generator_accepts_nql_files_without_external_tools(tmp_path, multi):
    path = tmp_path / "input.tm"
    path.write_text("entry = 1 R back 0 L HALT\nback = 0 L entry 1 R HALT\n", encoding="utf-8")
    text = to_lean(str(path), "Sample", multi=multi)
    assert _raw_table(text) == ["1R1", "-", "0L0", "-"]
    assert _state_names(text) == ["entry", "back"]
