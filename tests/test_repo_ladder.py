"""Metadata and rendering tests use temporary inputs, never ignored generated docs."""

from datetime import date
from unittest.mock import Mock

import yaml

from bb import ladder, repo
from bb.repo import Placement, Problem


def _write_problem(root, name, **overrides):
    directory = root / name
    directory.mkdir()
    data = {"title": name.title(), "statement": "There exists a witness.", "form": "Σ₁", "halts_iff": "true"}
    data.update(overrides)
    (directory / "problem.yaml").write_text(yaml.safe_dump(data, allow_unicode=True), encoding="utf-8")
    return directory


def test_load_problem_defaults_and_rig_types(tmp_path, monkeypatch):
    directory = _write_problem(tmp_path, "sample", placements=[{
        "id": "small", "states": 3, "method": "hand", "status": "claimed",
        "rigs": [{"subs": {"limit = 3": "limit = 1"}, "expect_halt": False}],
    }])
    monkeypatch.setattr(repo, "PROBLEMS", str(tmp_path))
    problem = repo.load_problem("sample")
    assert (problem.name, problem.title, problem.dir) == ("sample", "Sample", str(directory))
    assert (problem.form, problem.halts_iff, problem.notes) == ("Σ₁", "true", "")
    placement, = problem.placements
    assert (placement.id, placement.states, placement.symbols, placement.method, placement.status) == ("small", 3, 2, "hand", "claimed")
    assert (placement.source, placement.machine, placement.note, placement.date, placement.budget) == ("", "", "", "", 2_000_000_000)
    rig, = placement.rigs
    assert rig.subs == {"limit = 3": "limit = 1"}
    assert rig.expect_halt is False
    assert rig.note == ""


def test_load_problem_preserves_explicit_metadata_and_yaml_date(tmp_path, monkeypatch):
    _write_problem(tmp_path, "sample", notes="An explicit note.", placements=[{
        "id": "multi", "states": 4, "symbols": 3, "method": "assembled", "status": "tested",
        "source": "build.py", "machine": "machines/multi.txt", "note": "Placement note.",
        "date": date(2026, 9, 1), "budget": 123,
        "rigs": [{"subs": {"x": "y"}, "expect_halt": True, "note": "Known witness."}],
    }])
    monkeypatch.setattr(repo, "PROBLEMS", str(tmp_path))
    problem = repo.load_problem("sample")
    placement, = problem.placements
    assert problem.notes == "An explicit note."
    assert (placement.states, placement.symbols, placement.budget) == (4, 3, 123)
    assert (placement.source, placement.machine, placement.note) == ("build.py", "machines/multi.txt", "Placement note.")
    assert placement.date == "2026-09-01"
    assert placement.rigs == [repo.Rig({"x": "y"}, True, "Known witness.")]


def test_all_problems_is_sorted_and_ignores_directories_without_yaml(tmp_path, monkeypatch):
    _write_problem(tmp_path, "zeta")
    _write_problem(tmp_path, "alpha")
    (tmp_path / "unregistered").mkdir()
    (tmp_path / "README.txt").write_text("Not a problem.", encoding="utf-8")
    monkeypatch.setattr(repo, "PROBLEMS", str(tmp_path))
    problems = repo.all_problems()
    assert [problem.name for problem in problems] == ["alpha", "zeta"]
    assert all(problem.placements == [] for problem in problems)


def _placement(identifier, states, symbols=2, status="tested"):
    return Placement(identifier, states, symbols, "hand", status, "build.py", f"machines/{identifier}.tm", date="2026-09")


def _problem(name, placements, *, form="Π₁", halts_iff="false", notes=""):
    return Problem(name=name.lower(), title=name, statement=f"{name} statement.", form=form, halts_iff=halts_iff, dir=name.lower(), placements=placements, notes=notes)


def test_best_filters_alphabet_and_compares_states_not_status():
    multi = _placement("multi", 1, symbols=11)
    verified = _placement("verified", 9, status="verified")
    claimed = _placement("claimed", 4, status="claimed")
    tie = _placement("tie", 4, status="verified")
    problem = _problem("Example", [multi, verified, claimed, tie])
    assert problem.best() is claimed
    assert problem.best(11) is multi
    assert problem.best(3) is None
    assert _problem("Empty", []).best() is None
    assert problem.placements == [multi, verified, claimed, tie]


def _table_rows(text, heading):
    section = text.split(f"## {heading}\n", 1)[1].split("\n## ", 1)[0]
    return [line for line in section.splitlines() if line.startswith("|")][2:]


def _literature(problem, states, symbols=2, who="Author"):
    return {"problem": problem, "states": states, "symbols": symbols, "form": "Π₁", "who": who, "year": 2020, "status": "proved", "source": "source-id"}


def test_ladder_keeps_sources_separate_sorts_and_selects_binary_bounds(monkeypatch):
    literature = [
        _literature("Alpha (old)", 30),
        _literature("Only multi", 1, symbols=4),
        _literature("Beta", 7),
        _literature("Alpha (improved)", 12),
        _literature("Gamma (literature only)", 9),
        _literature("Delta", 5),
    ]
    problems = [
        _problem("Alpha", [_placement("alpha", 10, status="verified"), _placement("multi", 2, symbols=11)], notes="  Alpha notes.  "),
        _problem("Beta", [_placement("beta", 8)]),
        _problem("Delta", [_placement("delta", 5, status="verified")]),
        _problem("Only project", [_placement("only", 4, status="claimed")], form="Σ₁", halts_iff="true"),
        _problem("Project multi", [_placement("multi", 1, symbols=3)]),
    ]
    monkeypatch.setattr(ladder, "load_literature", Mock(return_value=literature))
    monkeypatch.setattr(ladder, "all_problems", Mock(return_value=problems))
    monkeypatch.setattr(ladder, "date", Mock(today=Mock(return_value=date(2026, 9, 9))))
    text = ladder.render()
    assert text.startswith("# The ladder\n")
    assert "on 2026-09-09." in text
    assert _table_rows(text, "Published placements") == [
        "| 5 | 2 | Delta | Π₁ | Author | 2020 | proved | source-id |",
        "| 7 | 2 | Beta | Π₁ | Author | 2020 | proved | source-id |",
        "| 9 | 2 | Gamma (literature only) | Π₁ | Author | 2020 | proved | source-id |",
        "| 12 | 2 | Alpha (improved) | Π₁ | Author | 2020 | proved | source-id |",
        "| 30 | 2 | Alpha (old) | Π₁ | Author | 2020 | proved | source-id |",
        "| 1 | 4 | Only multi | Π₁ | Author | 2020 | proved | source-id |",
    ]
    assert _table_rows(text, "This project's placements") == [
        "| 4 | 2 | Only project | Σ₁ | hand | 2026-09 | claimed | `problems/only project/machines/only.tm` |",
        "| 5 | 2 | Delta | Π₁ | hand | 2026-09 | verified | `problems/delta/machines/delta.tm` |",
        "| 8 | 2 | Beta | Π₁ | hand | 2026-09 | tested | `problems/beta/machines/beta.tm` |",
        "| 10 | 2 | Alpha | Π₁ | hand | 2026-09 | verified | `problems/alpha/machines/alpha.tm` |",
        "| 1 | 3 | Project multi | Π₁ | hand | 2026-09 | tested | `problems/project multi/machines/multi.tm` |",
        "| 2 | 11 | Alpha | Π₁ | hand | 2026-09 | tested | `problems/alpha/machines/multi.tm` |",
    ]
    assert _table_rows(text, "Best known 2-symbol bound per problem") == [
        "| 4 | Only project | this project (claimed) |",
        "| 5 | Delta | literature: Author 2020 |",
        "| 7 | Beta | literature: Author 2020 |",
        "| 9 | Gamma | literature: Author 2020 |",
        "| 10 | Alpha | this project (verified) |",
    ]
    assert "*Σ₁; the machine halts iff the statement is true.* Only project statement." in text
    assert "*Π₁; the machine halts iff the statement is false.* Alpha statement." in text
    assert "\nAlpha notes.\n" in text
    assert text.count("### ") == len(problems)


def test_literature_loader_and_render_cover_repository_metadata():
    literature = ladder.load_literature()
    assert literature
    required = {"problem", "form", "states", "symbols", "who", "year", "status", "source"}
    for entry in literature:
        assert required <= entry.keys()
        assert isinstance(entry["states"], int) and entry["states"] > 0
        assert isinstance(entry["symbols"], int) and entry["symbols"] > 0
    text = ladder.render()
    assert len(_table_rows(text, "Published placements")) == len(literature)
    assert len(_table_rows(text, "This project's placements")) == 16
    for problem in repo.all_problems():
        assert f"### {problem.title}\n" in text
        for placement in problem.placements:
            assert f"`problems/{problem.name}/{placement.machine}`" in text
