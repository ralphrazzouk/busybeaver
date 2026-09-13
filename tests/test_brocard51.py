"""Artifact regression for the Lean-verified Brocard repair and its archived bad predecessor."""
import importlib.util
from pathlib import Path

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem
from bb.tm_to_lean import to_lean

BROCARD = Path(ROOT) / "problems" / "brocard"


def test_repair_reproduces_the_verified_51_state_artifact():
    spec = importlib.util.spec_from_file_location("_brocard51_builder", BROCARD / "hand_brocard51.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    expected = NqlMachine.load(str(BROCARD / "machines" / "brocard_hand51.tm"))
    assert module.build() == expected


def test_repair_changes_only_the_two_overshoot_exits_and_adds_recovery():
    old = NqlMachine.load(str(BROCARD / "machines" / "brocard_hand50.tm"))
    repaired = NqlMachine.load(str(BROCARD / "machines" / "brocard_hand51.tm"))
    assert old.states == 50 and repaired.states == 51
    assert repaired.names == old.names + ["RECOVER_Q"]
    for i, (before, after) in enumerate(zip(old.table, repaired.table)):
        if old.names[i] in {"HD", "HE"}:
            assert before[:3] == (0, -1, old.names.index("NA"))
            assert after[:3] == (0, -1, 50)
            assert before[3:] == after[3:]
        else:
            assert before == after
    assert repaired.table[50] == (1, -1, old.names.index("NA"), 1, -1, 50)


def test_archived_countertrace_still_refers_to_the_original_table():
    source = BROCARD / "machines" / "brocard_hand50.tm"
    generated = to_lean(str(source), "M50", multi=True, ns="BBRank.Brocard50")
    stored = (Path(ROOT) / "lean/BBRank/Brocard50/Machine50.lean").read_text(encoding="utf-8")
    assert generated == stored


def test_failed_50_state_candidate_is_not_a_placement_or_best_bound():
    problem = load_problem("brocard")
    assert all(p.id != "hand-50" for p in problem.placements)
    best = problem.best()
    assert best is not None
    assert (best.id, best.states, best.status) == ("hand-51", 51, "verified")
