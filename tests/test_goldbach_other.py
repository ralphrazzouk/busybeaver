"""The 42-state machine for Goldbach's other conjecture, refined: exact table, the search sequence, the failure counter and the boot."""
import importlib.util
from pathlib import Path

from bb.nqltm import NqlMachine
from bb.repo import ROOT

DIRECTORY = Path(ROOT) / "problems" / "goldbach_other"
MACHINE = DIRECTORY / "machines" / "goldbach_other_hand42.tm"


def load_reference():
    spec = importlib.util.spec_from_file_location("_goldbach_other_reference", DIRECTORY / "reference.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def step_table(machine):
    return {(q, s): (row[3 * s], row[3 * s + 1], row[3 * s + 2]) for q, row in enumerate(machine.table) for s in (0, 1)}


def run(machine, table, limit, on_entry=None):
    """From the blank tape; call on_entry at every gadget entry on a block with a blank left neighbour."""
    g0 = machine.names.index("g0")
    tape, pos, q, steps = set(), 0, g0, 0
    while steps < limit:
        s = 1 if pos in tape else 0
        w, d, nq = table[(q, s)]
        if nq == -1:
            return ("HALT", machine.names[q], s, tape, pos)
        (tape.add if w else tape.discard)(pos)
        pos += d
        q = nq
        steps += 1
        if q == g0 and on_entry and (pos - 1) not in tape and on_entry(tape, pos, steps) is False:
            return ("STOP", steps, tape, pos)
    return ("LIMIT", steps)


def decode(tape, pos):
    def block(start, step):
        n = 0
        while start + step * n in tape:
            n += 1
        return n
    p = block(pos, 1)
    m = block(pos + p + 1, 1)
    k = block(pos + p + m + 2, 1)
    c = block(pos - 2, -1)
    return (c, p, m, k)


def expected_entries(n_max, prime):
    c = 0
    for n in range(3, n_max + 1, 2):
        a = 0
        while n - 2 * a * a >= 1:
            yield (c, n - 2 * a * a, 2 * a * a, 2 * a + 1)
            if prime(n - 2 * a * a):
                break
            a += 1
        else:
            c += 1


def test_builder_reproduces_the_stored_table():
    spec = importlib.util.spec_from_file_location("_goldbach_other_builder", DIRECTORY / "hand_goldbach_other42.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert module.build() == MACHINE.read_text(encoding="utf-8")
    machine = NqlMachine.load(str(MACHINE))
    assert machine.states == 42 and machine.names[0] == "g0"
    halts = [(machine.names[q], s) for (q, s), (_, _, t) in step_table(machine).items() if t == -1]
    assert halts == [("K2", 1)]


def test_every_test_entry_matches_the_reference_enumeration():
    reference = load_reference()
    machine = NqlMachine.load(str(MACHINE))
    expected = list(expected_entries(101, reference.is_prime))
    seen = []
    def record(tape, pos, steps):
        seen.append(decode(tape, pos))
        return len(seen) < len(expected)
    result = run(machine, step_table(machine), 50_000_000, record)
    assert result[0] == "STOP"
    assert seen == expected


def test_rig_with_every_prime_treated_as_composite_counts_two_failures_and_halts_at_the_third():
    machine = NqlMachine.load(str(MACHINE))
    table = step_table(machine)
    c1 = machine.names.index("C1")
    prime_exits = {(machine.names.index("g2"), 0), (machine.names.index("g3"), 0)}
    assert all(machine.names[table[key][2]] == "R1" for key in prime_exits)
    rig = {key: (w, d, c1 if key in prime_exits else t) for key, (w, d, t) in table.items()}
    entries = []
    result = run(machine, rig, 100_000, lambda tape, pos, steps: entries.append(decode(tape, pos)))
    assert result[0] == "HALT" and result[1:3] == ("K2", 1)
    assert [e[:2] for e in entries if e[2] == 0] == [(0, 3), (1, 5), (2, 7)]


def test_blank_boot_reaches_the_entry_for_three():
    machine = NqlMachine.load(str(MACHINE))
    entry = []
    run(machine, step_table(machine), 100, lambda tape, pos, steps: entry.append((decode(tape, pos), steps)) and False)
    assert entry[0] == ((0, 3, 0, 1), 16)
