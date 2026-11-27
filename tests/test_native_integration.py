"""Python parsing always runs; actual Rust tests skip only when rustc is absent."""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

from bb import native
from bb.nqltm import NqlMachine
from bb.repo import ROOT, all_problems

INVALID_MACHINES = [
    pytest.param("", ValueError, "empty machine", id="empty"),
    pytest.param(" \n\t\n", ValueError, "empty machine", id="blank"),
    pytest.param("A 0 R HALT 1 L HALT\n", ValueError, "expected name", id="missing-equals"),
    pytest.param(" = 0 R HALT 1 L HALT\n", ValueError, "invalid state name", id="empty-name"),
    pytest.param("A B = 0 R HALT 1 L HALT\n", ValueError, "invalid state name", id="name-with-spaces"),
    pytest.param("HALT = 0 R HALT 1 L HALT\n", ValueError, "invalid state name", id="reserved-name"),
    pytest.param("A = 0 R A 1 L A\n A = 1 L HALT 0 R HALT\n", ValueError, "duplicate state name", id="duplicate"),
    pytest.param("A = 0 R HALT\n", ValueError, "six transition tokens", id="incomplete"),
    pytest.param("A = 0 R HALT 1 L HALT extra\n", ValueError, "six transition tokens", id="extra-token"),
    pytest.param("A = 2 R HALT 1 L HALT\n", ValueError, "invalid write symbol", id="nonbinary-zero-branch"),
    pytest.param("A = 0 R HALT -1 L HALT\n", ValueError, "invalid write symbol", id="nonbinary-one-branch"),
    pytest.param("A = 01 R HALT 1 L HALT\n", ValueError, "invalid write symbol", id="multicharacter-write"),
    pytest.param("A = 0 right HALT 1 L HALT\n", ValueError, "invalid direction", id="invalid-zero-direction"),
    pytest.param("A = 0 R HALT 1 l HALT\n", ValueError, "invalid direction", id="lowercase-one-direction"),
    pytest.param("A = 0 R missing 1 L HALT\n", KeyError, "unknown target", id="unknown-zero-target"),
    pytest.param("A = 0 R HALT 1 L missing\n", KeyError, "unknown target", id="unknown-one-target"),
    pytest.param("A = 0 R halt 1 L HALT\n", KeyError, "unknown target", id="case-sensitive-halt"),
    pytest.param("A = 0 R HALT 1 L HALT\nB = 0 L missing 1 R B\n", KeyError, "unknown target", id="invalid-unreachable-row"),
    pytest.param("A = 0 R = 1 L HALT\n", ValueError, "invalid target name", id="equals-in-target"),
]


@pytest.mark.parametrize("text,error,message", INVALID_MACHINES)
def test_python_loader_rejects_invalid_files(tmp_path, text, error, message):
    path = tmp_path / "invalid.tm"
    path.write_text(text, encoding="utf-8")
    with pytest.raises(error, match=message) as caught:
        NqlMachine.load(str(path))
    assert str(path) in caught.value.args[0]


def test_python_loader_reports_physical_line_numbers(tmp_path):
    path = tmp_path / "invalid.tm"
    path.write_text("\nA = 0 R A 1 L A\n\nB = 0 R absent 1 L HALT\n", encoding="utf-8")
    with pytest.raises(KeyError) as caught:
        NqlMachine.load(str(path))
    assert f"{path}:4:" in caught.value.args[0]


@pytest.mark.parametrize("newline", ["\n", "\r\n"])
def test_python_loader_preserves_names_order_and_whitespace_separated_tokens(tmp_path, newline):
    path = tmp_path / "valid.tm"
    text = newline.join(["", "  !ENTRY\t=\t1  L main().0_(#2)\t0 R HALT  ", "", "main().0_(#2)=0 R !ENTRY 1 L HALT"])
    path.write_bytes(text.encode("utf-8"))
    machine = NqlMachine.load(str(path))
    assert machine.names == ["!ENTRY", "main().0_(#2)"]
    assert machine.table == [(1, -1, 1, 0, 1, -1), (0, 1, 0, 1, -1, -1)]
    assert machine.run(3) == (True, 3, {}, 1, -1)


@pytest.fixture(scope="module")
def rust_executable(tmp_path_factory):
    compiler = shutil.which("rustc")
    if compiler is None:
        pytest.skip("rustc is unavailable; Python and mocked backend tests still run")
    directory = tmp_path_factory.mktemp("tmrun-integration")
    executable = directory / ("tmrun.exe" if os.name == "nt" else "tmrun")
    source = Path(ROOT) / "tools/tmrun/tmrun.rs"
    result = subprocess.run([compiler, "-O", "-o", str(executable), str(source)], cwd=directory, capture_output=True, text=True, check=False, timeout=60)
    assert result.returncode == 0, f"Rust compilation failed:\n{result.stdout}\n{result.stderr}"
    assert executable.is_file()
    return executable


@pytest.mark.parametrize("text,error,message", INVALID_MACHINES)
def test_rust_loader_rejects_the_same_invalid_files(rust_executable, tmp_path, text, error, message):
    path = tmp_path / "invalid.tm"
    path.write_text(text, encoding="utf-8")
    result = subprocess.run([str(rust_executable), str(path), "0"], capture_output=True, text=True, check=False, timeout=5)
    assert result.returncode == 2
    assert result.stdout == ""
    assert message in result.stderr
    assert str(path) in result.stderr
    assert "panicked" not in result.stderr


def test_rust_loader_reports_physical_line_numbers(rust_executable, tmp_path):
    path = tmp_path / "invalid.tm"
    path.write_text("\nA = 0 R A 1 L A\n\nB = 0 R absent 1 L HALT\n", encoding="utf-8")
    result = subprocess.run([str(rust_executable), str(path), "0"], capture_output=True, text=True, check=False, timeout=5)
    assert result.returncode == 2
    assert f"{path}:4:" in result.stderr
    assert "unknown target" in result.stderr


@pytest.mark.parametrize("budget", ["not-a-number", "-1", "1.5", str(2**64)])
def test_rust_rejects_invalid_budget_instead_of_running_zero_steps(rust_executable, tmp_path, budget):
    path = tmp_path / "input.tm"
    path.write_text("A = 1 R HALT 0 L HALT\n", encoding="utf-8")
    result = subprocess.run([str(rust_executable), str(path), budget], capture_output=True, text=True, check=False, timeout=5)
    assert result.returncode == 2
    assert result.stdout == ""
    assert "max_steps must be a nonnegative 64-bit integer" in result.stderr


@pytest.mark.parametrize("text,budgets", [
    pytest.param("A = 1 R HALT 0 L HALT\n", [0, 1, 2], id="explicit-halt-write"),
    pytest.param("A = 0 L HALT 1 R HALT\n", [0, 1, 2], id="blank-halt"),
    pytest.param("\r\n !ENTRY\t= 1  L main().0_(#2)\t0 R HALT \r\nmain().0_(#2)=0 R !ENTRY 1 L HALT\r\n", [0, 1, 2, 3, 4], id="whitespace-forward-reference-erase"),
    pytest.param("A = 1 R B 1 L B\nB = 1 L A 0 L C\nC = 1 R HALT 1 L D\nD = 1 R D 0 R A\n", [0, 1, 31, 106, 107, 108], id="bb4"),
    pytest.param("A = 0 R A 1 R A\n", [65_535, 65_536, 65_537, 600_001], id="grow-right"),
    pytest.param("A = 0 L A 1 L A\n", [65_535, 65_536, 65_537, 600_001], id="grow-left"),
])
def test_compiled_rust_agrees_exactly_with_both_python_simulators(rust_executable, tmp_path, monkeypatch, text, budgets):
    monkeypatch.setattr(native, "native_path", lambda: str(rust_executable))
    path = tmp_path / "input.tm"
    path.write_bytes(text.encode("utf-8"))
    machine = NqlMachine.load(str(path))
    for budget in budgets:
        expected = machine.run(budget)[:4]
        assert machine.run_fast(budget, chunk=65_536) == expected
        assert native.run(str(path), budget, timeout=5) == expected


@pytest.mark.parametrize("direction,budget", [("L", 4_000_000), ("R", 4_000_001)])
def test_long_native_tape_is_complete_not_silently_empty(rust_executable, tmp_path, monkeypatch, direction, budget):
    # Sparse marks at both endpoints exercise the old limit without multi-million-entry dictionaries.
    monkeypatch.setattr(native, "native_path", lambda: str(rust_executable))
    period = 64
    phase = (budget - 2) % period
    lines = [f"entry = 1 {direction} q0 1 {direction} q0"]
    for state in range(period):
        write = int(state == phase)
        target = f"q{(state + 1) % period}"
        lines.append(f"q{state} = {write} {direction} {target} {write} {direction} {target}")
    path = tmp_path / "long-tape.tm"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    sign = -1 if direction == "L" else 1
    cells = {0: 1} | {sign * i: 1 for i in range(phase + 1, budget, period)}
    assert max(cells) - min(cells) + 1 == budget
    expected = (False, budget, cells, sign * budget)
    machine = NqlMachine.load(str(path))
    assert machine.run_fast(budget, chunk=65_536) == expected
    assert native.run(str(path), budget, timeout=10) == expected


def test_compiled_rust_agrees_on_all_committed_binary_placements(rust_executable, monkeypatch):
    monkeypatch.setattr(native, "native_path", lambda: str(rust_executable))
    count = 0
    for problem in all_problems():
        for placement in problem.placements:
            if placement.symbols != 2:
                continue
            path = str(Path(problem.dir) / placement.machine)
            machine = NqlMachine.load(path)
            assert machine.states == placement.states
            expected = machine.run(1_000)[:4]
            assert native.run(path, 1_000, timeout=5) == expected, (problem.name, placement.id)
            count += 1
    assert count == 48
