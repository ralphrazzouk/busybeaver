"""Independent, bounded tests of an arithmetic experiment; no binary TM or state bound is claimed."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

MARKOV = Path(__file__).resolve().parents[1] / "problems" / "markov"


def _load(name):
    spec = importlib.util.spec_from_file_location(f"_test_markov_{name}", MARKOV / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


staircase = _load("staircase")
reference = _load("reference")


@pytest.fixture
def program2(monkeypatch):
    # Isolate the existing modules' sibling imports and sys.path mutations from other tests.
    monkeypatch.setattr(sys, "path", sys.path.copy())
    monkeypatch.setitem(sys.modules, "reference", reference)
    monkeypatch.setitem(sys.modules, "program", _load("program"))
    return _load("program2")


def test_four_quantity_initialization():
    for z in range(2, 501):
        assert staircase._initialize(3 * z) == (z * z - 1, 3 * (z * z - 1), z + 1)


@pytest.mark.parametrize("z", range(2, 101))
def test_pairs_against_independent_brute_force(z):
    unordered = reference.pairs_with_max(z)
    expected = sorted(set(unordered) | {(y, x) for x, y in unordered})
    # More than z ordered hits is impossible; this threshold prevents truncating the comparison.
    events = list(staircase.run(z, z + 1, include_pairs=True))
    current = [event for event in events if event[1] == z]
    assert sorted((event[2], event[3]) for event in current if event[0] == "pair") == expected
    assert [event for event in current if event[0] == "hit"] == [("hit", z, h) for h in range(1, len(expected) + 1)]
    assert current[0] == ("round", z, (z - 1) * (z - 2))
    assert not any(event[0] == "halt" for event in events)


@pytest.mark.parametrize("halt_threshold,halt_z", [(1, 2), (2, 5), (3, None)])
def test_program2_events_through_500(program2, halt_threshold, halt_z):
    expected = [event for event in program2.run(500, halt_threshold) if event[0] in ("round", "hit", "halt")]
    actual = list(staircase.run(500, halt_threshold))
    assert actual == expected
    assert [event for event in actual if event[0] == "halt"] == ([] if halt_z is None else [("halt", halt_z, halt_threshold)])
    instrumented = list(staircase.run(500, halt_threshold, include_pairs=True))
    assert [event for event in instrumented if event[0] != "pair"] == actual
    assert all(index + 1 < len(instrumented) and instrumented[index + 1][0] == "hit" for index, event in enumerate(instrumented) if event[0] == "pair")
    assert sum(event[0] == "pair" for event in instrumented) == sum(event[0] == "hit" for event in actual)


@pytest.mark.parametrize("halt_threshold", [1, 2, 3])
def test_diagonal_z2_counts_once_before_stopping(halt_threshold):
    expected = [("round", 2, 0), ("pair", 2, 1, 1), ("hit", 2, 1)]
    if halt_threshold == 1:
        expected.append(("halt", 2, 1))
    assert list(staircase.run(2, halt_threshold, include_pairs=True)) == expected


@pytest.mark.parametrize("halt_threshold", [1, 2, 3, 4])
def test_synthetic_third_hit(halt_threshold):
    # Deliberately non-Markov seed: R follows 0,30,16,0; the first zero emits twice and the final diagonal zero emits once.
    expected = [("hit", h) for h in range(1, min(halt_threshold, 3) + 1)]
    if halt_threshold <= 3:
        expected.append(("halt", halt_threshold))
    assert list(staircase.scan(0, 30, 8, 6, halt_threshold)) == expected


@pytest.mark.parametrize("z_max", [-1, 0, 1])
def test_no_rounds_below_two(z_max):
    assert list(staircase.run(z_max)) == []


@pytest.mark.parametrize("halt_threshold", [0, -1])
def test_reject_nonpositive_threshold(halt_threshold):
    with pytest.raises(ValueError, match="halt_threshold must be positive"):
        list(staircase.run(2, halt_threshold))
    with pytest.raises(ValueError, match="halt_threshold must be positive"):
        list(staircase.scan(3, 9, 3, 6, halt_threshold))
