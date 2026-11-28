"""Check committed machine data without compilers, rigs, or downloaded resources."""

import importlib.util
import sys
from itertools import groupby
from pathlib import Path

from bb.minimize import minimize_nql
from bb.nqltm import NqlMachine
from bb.repo import ROOT, all_problems

EXPECTED_PLACEMENTS = {
    "almost_perfect": {"hand-30": (30, 2)},
    "brocard": {"hand-51": (51, 2), "tme-98": (98, 2), "tme-114": (114, 2), "nql-323": (323, 2)},
    "cuboid": {"tme-192": (192, 2), "tme-212": (212, 2)},
    "goldbach_other": {"hand-42": (42, 2)},
    "erdos_straus": {"tme-198": (198, 2), "tme-223": (223, 2), "nql-637": (637, 2)},
    "fermat": {"tme-167": (167, 2), "tme-211": (211, 2)},
    "giuga": {"hand-82": (82, 2), "hand-83": (83, 2), "tme-187": (187, 2)},
    "goldbach": {"tme-113": (113, 2), "tme-166": (166, 2)},
    "legendre": {"hand-26": (26, 2), "hand-29": (29, 2), "tme-97": (97, 2), "tme-129": (129, 2), "nql-460": (460, 2)},
    "lehmer": {"tme-129": (129, 2), "tme-151": (151, 2)},
    "lemoine": {"hand-29": (29, 2), "hand-31": (31, 2)},
    "markov": {"hand-65": (65, 2), "tme-140": (140, 2), "tme-156": (156, 2), "nql-349": (349, 2), "asm-73x11": (73, 11)},
    "quasiperfect": {"hand-30": (30, 2)},
    "odd_multiperfect": {"hand-31": (31, 2)},
    "oddperfect": {"hand-29": (29, 2), "hand-30": (30, 2), "hand-34": (34, 2), "hand-43": (43, 2), "tme-96": (96, 2), "tme-116": (116, 2), "tme-121": (121, 2), "nql-351": (351, 2)},
    "oppermann": {"hand-28": (28, 2), "hand-29": (29, 2)},
    "weak_collatz": {"hand-43": (43, 2), "hand-51": (51, 2), "tme-101": (101, 2), "tme-141": (141, 2)},
    "zaremba": {"hand-76": (76, 2), "hand-86": (86, 2), "tme-153": (153, 2)},
}


def test_all_problem_metadata_counts_and_files():
    problems = all_problems()
    assert [p.name for p in problems] == sorted(EXPECTED_PLACEMENTS)
    for problem in problems:
        assert problem.title and problem.statement
        assert (problem.form, problem.halts_iff) == ("Π₁", "false")
        assert len({p.id for p in problem.placements}) == len(problem.placements)
        assert {p.id: (p.states, p.symbols) for p in problem.placements} == EXPECTED_PLACEMENTS[problem.name]
        for placement in problem.placements:
            context = (problem.name, placement.id)
            assert placement.method in {"nql", "tmbuilder", "assembled", "hand"}, context
            assert placement.status in {"claimed", "tested", "verified"}, context
            assert isinstance(placement.date, str) and placement.date, context
            assert placement.budget > 0, context
            for relative in (placement.source, placement.machine):
                assert relative and not Path(relative).is_absolute(), context
                path = Path(problem.dir) / relative
                assert path.resolve().is_relative_to(Path(problem.dir).resolve()), context
                assert path.is_file(), path
            for rig in placement.rigs:
                assert type(rig.expect_halt) is bool, context
                assert rig.subs and all(isinstance(k, str) and isinstance(v, str) for k, v in rig.subs.items()), context
            path = Path(problem.dir) / placement.machine
            if placement.symbols == 2:
                machine = NqlMachine.load(str(path))
                assert machine.states == placement.states, context
                assert len(machine.table) == len(machine.names), context
                for row in machine.table:
                    for write, move, target in (row[:3], row[3:]):
                        assert write in (0, 1) and move in (-1, 1), context
                        assert target == -1 or 0 <= target < machine.states, context
            else:
                lines = path.read_text(encoding="utf-8").splitlines()
                symbols = next(line.removeprefix("# symbols: ").split() for line in lines if line.startswith("# symbols: "))
                rows = [line.split() for line in lines if line.strip() and not line.startswith("#")]
                assert len(symbols) == placement.symbols, context
                assert len(rows) == placement.states, context
                names = {row[0] for row in rows}
                assert len(names) == placement.states, context
                for row in rows:
                    assert len(row) == placement.symbols + 1, context
                    for cell in row[1:]:
                        assert cell[0] in symbols and cell[1] in "LR", context
                        assert cell[2:] == "-" or cell[2:] in names, context


def test_tmbuilder_artifacts_are_partition_irreducible_and_share_framework_rows():
    """This is table partition refinement, not a proof of global TM minimality."""
    core_prefixes = ("0a.", "0b.", "1.", "2.")
    core_rows = None
    count = 0
    hand_only = {"lemoine", "oppermann", "quasiperfect", "almost_perfect", "goldbach_other", "odd_multiperfect"}
    for problem in all_problems():
        placements = [p for p in problem.placements if p.method == "tmbuilder"]
        assert bool(placements) == (problem.name not in hand_only), problem.name
        for placement in placements:
            machine = NqlMachine.load(str(Path(problem.dir) / placement.machine))
            minimized = minimize_nql(machine)
            assert minimized == machine, (problem.name, placement.id)
            assert minimize_nql(minimized) == minimized, (problem.name, placement.id)
            rows = {}
            for name, row in zip(machine.names, machine.table):
                if name.startswith(core_prefixes):
                    w0, d0, n0, w1, d1, n1 = row
                    rows[name] = (w0, d0, machine.names[n0] if n0 >= 0 else "HALT", w1, d1, machine.names[n1] if n1 >= 0 else "HALT")
            assert len(rows) == 31, (problem.name, placement.id)
            if core_rows is None:
                core_rows = rows
            else:
                assert rows == core_rows, (problem.name, placement.id)
            count += 1
    assert count == 23


def _register_values(cells, names):
    # Decode consecutive occupied positions independently of bb.tme (which imports TMBuilder).
    runs = [len(list(group)) for _, group in groupby(enumerate(sorted(cells)), key=lambda pair: pair[1] - pair[0])]
    assert len(runs) >= len(names)
    return dict(zip(names, (length - 1 for length in reversed(runs[-len(names):])), strict=True))


def test_markov_156_boots_at_exact_step_and_runs_past_boot():
    machine = NqlMachine.load(str(Path(ROOT) / "problems/markov/machines/markov_tme.tm"))
    names = ["z", "d0", "d", "c", "e0", "g", "e", "hr", "f", "s"]
    halted, steps, cells, head, state = machine.run(41_871)
    assert machine.states == 156
    assert (halted, steps, head, machine.names[state]) == (False, 41_871, -19, "main().0")
    assert cells == {position: 1 for position in [-20, *range(33, 298, 2), 298, *range(300, 437, 2)]}
    assert _register_values(cells, names) == dict.fromkeys(names, 0)
    assert machine.run_fast(41_871, chunk=257) == (halted, steps, cells, head)
    result = machine.run_fast(200_000, chunk=1024)
    assert result[:2] == (False, 200_000)
    assert result == machine.run(200_000)[:4]
    assert _register_values(result[2], names)["z"] >= 1


def test_assembled_73x11_reproduces_committed_machine(monkeypatch):
    # handbuilt imports a sibling as `program` and edits sys.path; isolate both side effects.
    monkeypatch.setattr(sys, "path", sys.path.copy())
    monkeypatch.delitem(sys.modules, "program", raising=False)
    source = Path(ROOT) / "problems/markov/handbuilt.py"
    spec = importlib.util.spec_from_file_location("_bb_test_handbuilt", source)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(module)
        assembly = module.build(3)
    finally:
        sys.modules.pop("program", None)
    assert len(assembly.order) == 73
    assert len(assembly.syms) == 11
    committed = (source.parent / "machines/markov_73x11.txt").read_text(encoding="utf-8")
    assert assembly.to_text("hand-built Markov machine") == committed
    assert len(assembly.to_table()) == 73 * 11
    assert assembly.halting_transitions() == [("hit.c2", "H")]
