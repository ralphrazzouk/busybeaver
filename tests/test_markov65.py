"""Exact artifact and literal-execution regressions for the actual Lean-verified Markov65 table."""
import importlib.util
from math import isqrt
from pathlib import Path

from bb.nqltm import NqlMachine
from bb.repo import ROOT, load_problem
from test_oddperfect30 import SeededRun

DIRECTORY = Path(ROOT) / "problems" / "markov"
MACHINE_PATH = DIRECTORY / "machines" / "markov_hand65.tm"


def clean(z, q, a, capacity, hit=0):
    assert z >= 2 and q >= 0 and a >= 0 and hit in (0, 1)
    assert capacity >= z + q + a + 3
    return (set(range(z)) | set(range(z + 1, z + q + 1))
            | set(range(z + q + 2, z + q + a + 2)) | {capacity}
            | ({capacity + 1} if hit else set()))


def run_length(cells, start):
    end = start
    while end in cells:
        end += 1
    return end - start


def pairs(z):
    return [(x, y) for x in range(1, z + 1) for y in range(x, z + 1)
            if x*x + y*y + z*z == 3*x*y*z]


def test_generator_reproduces_all_65_states_and_genuine_halt():
    spec = importlib.util.spec_from_file_location("_markov65_builder", DIRECTORY / "hand_markov65.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    actual = NqlMachine.load(str(MACHINE_PATH))
    assert module.build() == actual
    assert actual.states == 65 and actual.names[0] == "start"
    assert [(name, symbol) for name, row in zip(actual.names, actual.table)
            for symbol, target in enumerate((row[2], row[5])) if target == -1] == [("HIT", 1)]


def test_continuous_blank_rounds_and_all_candidate_tapes():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "start")
    previous = None
    candidates, hits = [], []
    current = None
    while True:
        if run.at("ROUND_QSEP") and run.head not in run.cells:
            z = run_length(run.cells, 0)
            if z == 14 and run.head == z + 1:
                break
        if run.at("A_CHECK") and previous == "CANDIDATE":
            z = run_length(run.cells, 0)
            q = run_length(run.cells, z + 1)
            a = run_length(run.cells, z + q + 2)
            capacity = z*z + z + 3
            assert q > 0 and q % (3*z - 2) == 0
            x = q // (3*z - 2)
            assert a == z*z - (3*z - 2)*x*x >= 0
            assert run.head == z + q + 2
            hit = int(capacity + 1 in run.cells)
            assert run.cells == clean(z, q, a, capacity, hit)
            candidates.append((z, x))
            current = z, x, capacity
        if current is not None and run.at("HIT") and run.head == current[2] + 1:
            z, x, _ = current
            expected = [(a, b) for a, b in pairs(z) if a == x]
            assert len(expected) == 1
            hits.append((z, expected[0]))
        previous = machine.names[run.state]
        assert run.steps < 3_000_000, "bounded run did not reach round 14"
        run.advance()
    expected_candidates = [(z, x) for z in range(2, 14)
                           for x in range(1, isqrt(z*z // (3*z - 2)) + 1)]
    assert candidates == expected_candidates
    assert hits == [(z, pair) for z in range(2, 14) for pair in pairs(z)]
    assert run.state != -1


def test_zero_cutoff_and_positive_hit_both_reach_second_hit_halt():
    machine = NqlMachine.load(str(MACHINE_PATH))
    for z in (2, 5, 13):
        x, _ = pairs(z)[0]
        q = (3*z - 2)*x
        a = z*z - (3*z - 2)*x*x
        capacity = z*z + z + 3
        run = SeededRun(machine, "A_CHECK", clean(z, q, a, capacity, hit=1), z + q + 2)
        run.until(lambda r: r.state == -1, limit=1_000_000)
        assert run.head == capacity + 2
        assert capacity in run.cells and capacity + 1 in run.cells


def test_unmodified_table_naturally_takes_two_hits_on_synthetic_input():
    machine = NqlMachine.load(str(MACHINE_PATH))
    # Deliberately noncanonical round data: this is halt-path coverage, not a Markov counterexample.
    run = SeededRun(machine, "A_CHECK", clean(2, 20, 96, 121), 24)
    observed = []
    while run.state != -1:
        if run.at("HIT") and run.head == 122:
            observed.append(int(run.head in run.cells))
        assert run.steps < 100_000
        run.advance()
    assert observed == [0, 1]
    assert run.head == 123


def test_independent_repository_runner_agrees_on_blank_prefix():
    machine = NqlMachine.load(str(MACHINE_PATH))
    run = SeededRun(machine, "start")
    for _ in range(25_000):
        run.advance()
    halted, steps, cells, head, state = machine.run(25_000)
    assert not halted
    assert (steps, set(cells), head, state) == (run.steps, run.cells, run.head, run.state)


def test_verified_predecessor_retained():
    problem = load_problem("markov")
    entries = {p.id: p for p in problem.placements}
    assert (entries["hand-65"].states, entries["hand-65"].status) == (65, "verified")
    assert (entries["tme-140"].states, entries["tme-140"].status) == (140, "verified")
    assert problem.best() is entries["hand-65"]
