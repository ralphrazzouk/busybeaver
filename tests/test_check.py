"""Release-check regressions: a hand generator is not a behavioral test."""
from unittest.mock import Mock

from bb import check
from bb.repo import Placement, Problem


def example(tmp_path, *, states=1, symbols=2):
    (tmp_path / "machine.tm").write_text("q = 0 R q 1 R q\n", encoding="utf-8")
    placement = Placement("hand-test", states, symbols, "hand", "verified", "generator.py", "machine.tm", budget=100)
    problem = Problem("example", "Example", "A statement", "Π₁", "false", str(tmp_path), [placement])
    return problem, placement


def test_hand_check_runs_stored_table_without_invoking_generator(tmp_path, monkeypatch, capsys):
    problem, _ = example(tmp_path)
    native = Mock(return_value=(False, 100, {}, 100))
    generator = Mock(side_effect=AssertionError("must not invoke a write-only generator as --check"))
    monkeypatch.setattr(check.native, "run", native)
    monkeypatch.setattr(check.subprocess, "run", generator)
    assert check.check_problem(problem)
    native.assert_called_once_with(str(tmp_path / "machine.tm"), 100)
    generator.assert_not_called()
    assert "not a proof" in capsys.readouterr().out


def test_hand_check_rejects_wrong_state_count_before_simulating(tmp_path, monkeypatch):
    problem, placement = example(tmp_path, states=2)
    native = Mock()
    monkeypatch.setattr(check.native, "run", native)
    assert not check.check_hand(problem, placement)
    native.assert_not_called()


def test_hand_check_does_not_accept_a_halt_as_prefix_success(tmp_path, monkeypatch):
    problem, placement = example(tmp_path)
    monkeypatch.setattr(check.native, "run", Mock(return_value=(True, 3, {}, 0)))
    assert not check.check_hand(problem, placement)


def test_hand_check_fails_closed_for_unsupported_alphabet(tmp_path, monkeypatch):
    problem, placement = example(tmp_path, symbols=3)
    native = Mock()
    monkeypatch.setattr(check.native, "run", native)
    assert not check.check_hand(problem, placement)
    native.assert_not_called()


def test_stored_artifact_check_rejects_a_wrong_declared_count(tmp_path, capsys):
    problem, placement = example(tmp_path, states=2)
    assert not check.check_stored(problem, placement)
    assert "stored table has 1 states != declared 2" in capsys.readouterr().out


def test_stored_artifact_check_rejects_a_rebuilt_table_that_differs(tmp_path):
    problem, placement = example(tmp_path)
    (tmp_path / "other.tm").write_text("q = 1 R q 1 R q\n", encoding="utf-8")
    assert check.check_stored(problem, placement, check.NqlMachine.load(str(tmp_path / "machine.tm")))
    assert not check.check_stored(problem, placement, check.NqlMachine.load(str(tmp_path / "other.tm")))


def test_every_registered_stored_table_matches_its_declared_count():
    from bb.repo import all_problems
    assert all(check.check_stored(p, pl) for p in all_problems() for pl in p.placements)
