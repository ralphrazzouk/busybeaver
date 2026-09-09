"""Exercise native selection/protocol with mocks; never run or require rustc."""

import os
import subprocess
from pathlib import Path
from unittest.mock import Mock

import pytest

from bb import native
from bb.nqltm import NqlMachine


@pytest.fixture(autouse=True)
def isolated_native(tmp_path, monkeypatch):
    monkeypatch.setattr(native, "_state", {})
    monkeypatch.setattr(native, "SRC", str(tmp_path / "tmrun.rs"))
    monkeypatch.setattr(native, "EXE", str(tmp_path / "tmrun.exe"))
    which = Mock(return_value=None)
    runner = Mock(side_effect=AssertionError("Unexpected external process"))
    monkeypatch.setattr(native.shutil, "which", which)
    monkeypatch.setattr(native.subprocess, "run", runner)
    return which, runner


def test_unavailable_native_is_cached_without_compiling(isolated_native):
    which, runner = isolated_native
    assert native.native_path() is None
    assert native.native_path() is None
    which.assert_called_once_with("rustc")
    runner.assert_not_called()


def test_existing_binary_is_used_without_rust(tmp_path, isolated_native):
    which, runner = isolated_native
    (tmp_path / "tmrun.exe").write_bytes(b"test double, never executed")
    assert native.native_path() == native.EXE
    assert native.native_path() == native.EXE
    which.assert_not_called()
    runner.assert_not_called()


def test_rust_without_source_does_not_attempt_build(monkeypatch, isolated_native):
    _, runner = isolated_native
    monkeypatch.setattr(native.shutil, "which", Mock(return_value="rustc"))
    assert native.native_path() is None
    runner.assert_not_called()


def test_native_build_command_and_cache(tmp_path, monkeypatch):
    (tmp_path / "tmrun.rs").write_text("// Test source; compilation is mocked.\n", encoding="utf-8")
    monkeypatch.setattr(native.shutil, "which", Mock(return_value="rustc"))

    def compile_stub(*args, **kwargs):
        Path(args[0][3]).write_bytes(b"compiled test double")
        return subprocess.CompletedProcess(args[0], 0)

    compiler = Mock(side_effect=compile_stub)
    monkeypatch.setattr(native.subprocess, "run", compiler)
    assert native.native_path() == native.EXE
    command = compiler.call_args.args[0]
    assert command[:3] == ["rustc", "-O", "-o"]
    assert command[4:] == [native.SRC]
    assert Path(command[3]).parent.parent == tmp_path
    assert command[3] != native.EXE
    compiler.assert_called_once_with(command, check=True, capture_output=True, cwd=str(tmp_path), timeout=300)
    assert Path(native.EXE).read_bytes() == b"compiled test double"
    assert not Path(command[3]).exists()
    assert native.native_path() == native.EXE
    assert compiler.call_count == 1


@pytest.mark.parametrize("failure", [subprocess.CalledProcessError(1, "rustc"), subprocess.TimeoutExpired("rustc", 300)])
def test_build_failure_falls_back_and_is_cached(tmp_path, monkeypatch, capsys, failure):
    (tmp_path / "tmrun.rs").write_text("// Test source.\n", encoding="utf-8")
    monkeypatch.setattr(native.shutil, "which", Mock(return_value="rustc"))
    compiler = Mock(side_effect=failure)
    monkeypatch.setattr(native.subprocess, "run", compiler)
    assert native.native_path() is None
    assert "falling back to Python" in capsys.readouterr().err
    assert native.native_path() is None
    assert compiler.call_count == 1


def test_build_without_output_does_not_claim_available(tmp_path, monkeypatch):
    (tmp_path / "tmrun.rs").write_text("// Test source.\n", encoding="utf-8")
    monkeypatch.setattr(native.shutil, "which", Mock(return_value="rustc"))
    monkeypatch.setattr(native.subprocess, "run", Mock(return_value=subprocess.CompletedProcess([], 0)))
    assert native.native_path() is None


def test_python_fallback_returns_exact_loaded_machine_result(tmp_path, isolated_native):
    _, runner = isolated_native
    path = tmp_path / "input.tm"
    path.write_text("entry = 1 L finish 0 R HALT\nfinish = 1 L HALT 0 R HALT\n", encoding="utf-8")
    assert native.run(str(path), 10, timeout=1) == (True, 2, {-1: 1, 0: 1}, -2)
    assert native.run.__doc__ is not None
    assert "Python fallback is step-bounded but has no wall-clock timeout" in native.run.__doc__
    runner.assert_not_called()


@pytest.mark.parametrize("budget", [0, 1, 17])
def test_fallback_forwards_exact_budget(tmp_path, monkeypatch, budget):
    result = (False, budget, {}, -budget)
    machine = Mock(run_fast=Mock(return_value=result))
    loader = Mock(return_value=machine)
    monkeypatch.setattr(NqlMachine, "load", loader)
    path = str(tmp_path / "mock-input.tm")
    assert native.run(path, budget) == result
    loader.assert_called_once_with(path)
    machine.run_fast.assert_called_once_with(budget)


@pytest.mark.parametrize("stdout,expected", [
    ("halted 1\nsteps 4\nhead -3\ntape -4 10101\n", (True, 4, {-4: 1, -2: 1, 0: 1}, -3)),
    ("halted 0\nsteps 17\nhead 17\ntape 0 \n", (False, 17, {}, 17)),
    ("halted 1\nsteps 1\nhead 1\ntape 0 \n", (True, 1, {}, 1)),
])
def test_native_protocol_decodes_sparse_tape_and_forwards_timeout(tmp_path, monkeypatch, stdout, expected):
    monkeypatch.setattr(native, "native_path", Mock(return_value=native.EXE))
    runner = Mock(return_value=subprocess.CompletedProcess([], 0, stdout, ""))
    monkeypatch.setattr(native.subprocess, "run", runner)
    path = str(tmp_path / "mock-input.tm")
    assert native.run(path, 17, timeout=9) == expected
    runner.assert_called_once_with([native.EXE, path, "17"], capture_output=True, text=True, check=False, timeout=9)


def test_native_nonzero_exit_is_not_silently_a_python_fallback(tmp_path, monkeypatch):
    monkeypatch.setattr(native, "native_path", Mock(return_value=native.EXE))
    monkeypatch.setattr(native.subprocess, "run", Mock(return_value=subprocess.CompletedProcess([], 2, "", " malformed input\n")))
    path = str(tmp_path / "mock-input.tm")
    with pytest.raises(RuntimeError) as error:
        native.run(path, 10)
    assert str(error.value) == f"tmrun failed on {path}: malformed input"


def test_native_run_timeout_propagates(tmp_path, monkeypatch):
    monkeypatch.setattr(native, "native_path", Mock(return_value=native.EXE))
    monkeypatch.setattr(native.subprocess, "run", Mock(side_effect=subprocess.TimeoutExpired(native.EXE, 1)))
    with pytest.raises(subprocess.TimeoutExpired):
        native.run(str(tmp_path / "mock-input.tm"), 10, timeout=1)


def test_agreement_without_native_does_not_run_a_large_python_budget(monkeypatch):
    runner = Mock(side_effect=AssertionError("Should not simulate when native is unavailable"))
    monkeypatch.setattr(native, "run", runner)
    assert native.check_agreement("not-opened.tm", 2_000_000_000) is True
    runner.assert_not_called()


@pytest.mark.parametrize("result,agrees", [
    ((True, 1, {0: 1}, 1), True),
    ((False, 1, {0: 1}, 1), False),
    ((True, 2, {0: 1}, 1), False),
    ((True, 1, {-1: 1}, 1), False),
    ((True, 1, {0: 1}, -1), False),
], ids=["equal", "halting", "steps", "tape-not-just-count", "head"])
def test_agreement_checks_every_result_field(tmp_path, monkeypatch, result, agrees):
    path = str(tmp_path / "mock-input.tm")
    monkeypatch.setattr(native, "native_path", Mock(return_value=native.EXE))
    runner = Mock(return_value=result)
    machine = Mock(run_fast=Mock(return_value=(True, 1, {0: 1}, 1)))
    loader = Mock(return_value=machine)
    monkeypatch.setattr(native, "run", runner)
    monkeypatch.setattr(NqlMachine, "load", loader)
    assert native.check_agreement(path, 9) is agrees
    runner.assert_called_once_with(path, 9)
    loader.assert_called_once_with(path)
    machine.run_fast.assert_called_once_with(9)


def _timestamped_files(tmp_path, source_time, executable_time):
    source = tmp_path / "tmrun.rs"
    executable = tmp_path / "tmrun.exe"
    source.write_text("// Original source.\n", encoding="utf-8")
    executable.write_bytes(b"old binary")
    os.utime(source, (source_time, source_time))
    os.utime(executable, (executable_time, executable_time))
    return source, executable


def test_current_binary_with_source_does_not_require_rust(tmp_path, isolated_native):
    which, runner = isolated_native
    _timestamped_files(tmp_path, 1_600_000_000, 1_600_000_002)
    assert native.native_path() == native.EXE
    assert native.native_path() == native.EXE
    which.assert_not_called()
    runner.assert_not_called()


def test_stale_binary_without_rust_uses_python_not_old_binary(tmp_path, isolated_native, capsys):
    which, runner = isolated_native
    _, executable = _timestamped_files(tmp_path, 1_600_000_002, 1_600_000_000)
    assert native.native_path() is None
    assert native.native_path() is None
    which.assert_called_once_with("rustc")
    runner.assert_not_called()
    assert "stale" in capsys.readouterr().err
    assert executable.read_bytes() == b"old binary"
    path = tmp_path / "input.tm"
    path.write_text("A = 1 R HALT 0 L HALT\n", encoding="utf-8")
    assert native.run(str(path), 2) == (True, 1, {0: 1}, 1)
    runner.assert_not_called()


def test_stale_binary_is_rebuilt_atomically_with_discovered_compiler(tmp_path, monkeypatch):
    _, executable = _timestamped_files(tmp_path, 1_600_000_002, 1_600_000_000)
    compiler_path = str(tmp_path / "compiler with spaces" / "rustc")
    monkeypatch.setattr(native.shutil, "which", Mock(return_value=compiler_path))

    def compile_stub(command, **kwargs):
        assert command[:3] == [compiler_path, "-O", "-o"]
        assert command[4] == native.SRC
        assert executable.read_bytes() == b"old binary"
        assert Path(command[3]) != executable
        Path(command[3]).write_bytes(b"new binary")
        return subprocess.CompletedProcess(command, 0)

    compiler = Mock(side_effect=compile_stub)
    monkeypatch.setattr(native.subprocess, "run", compiler)
    assert native.native_path() == native.EXE
    assert executable.read_bytes() == b"new binary"
    assert native.native_path() == native.EXE
    assert compiler.call_count == 1
    assert list(tmp_path.glob(".tmrun-build-*")) == []


def test_failed_stale_rebuild_preserves_old_file_but_never_runs_it(tmp_path, monkeypatch):
    _, executable = _timestamped_files(tmp_path, 1_600_000_002, 1_600_000_000)
    monkeypatch.setattr(native.shutil, "which", Mock(return_value="rustc"))

    def failed_compile(command, **kwargs):
        Path(command[3]).write_bytes(b"partial output")
        raise subprocess.CalledProcessError(1, command)

    compiler = Mock(side_effect=failed_compile)
    monkeypatch.setattr(native.subprocess, "run", compiler)
    assert native.native_path() is None
    assert executable.read_bytes() == b"old binary"
    assert native.native_path() is None
    assert compiler.call_count == 1
    assert list(tmp_path.glob(".tmrun-build-*")) == []


def test_source_update_invalidates_cached_binary_decision(tmp_path, isolated_native):
    _, runner = isolated_native
    source, executable = _timestamped_files(tmp_path, 1_600_000_000, 1_600_000_002)
    assert native.native_path() == native.EXE
    os.utime(source, (1_600_000_004, 1_600_000_004))
    assert native.native_path() is None
    os.utime(executable, (1_600_000_006, 1_600_000_006))
    assert native.native_path() == native.EXE
    executable.unlink()
    assert native.native_path() is None
    runner.assert_not_called()


def test_source_change_during_build_is_not_installed(tmp_path, monkeypatch):
    source, executable = _timestamped_files(tmp_path, 1_600_000_002, 1_600_000_000)
    monkeypatch.setattr(native.shutil, "which", Mock(return_value="rustc"))

    def compile_stub(command, **kwargs):
        Path(command[3]).write_bytes(b"built from old source")
        source.write_text("// Changed during compilation.\n", encoding="utf-8")
        return subprocess.CompletedProcess(command, 0)

    monkeypatch.setattr(native.subprocess, "run", Mock(side_effect=compile_stub))
    assert native.native_path() is None
    assert executable.read_bytes() == b"old binary"


@pytest.mark.parametrize("output", [
    "halted 1\nsteps 1\nhead 1\n",
    "halted 1\nsteps 1\nhead 1\ntape 0 1",
    "halted 1\nsteps 1\nhead 1\ntape 0 1\ntape 0 \n",
    "halted 2\nsteps 1\nhead 1\ntape 0 1\n",
    "halted 1\nsteps -1\nhead 1\ntape 0 1\n",
    "halted 1\nsteps 11\nhead 1\ntape 0 1\n",
    "halted 0\nsteps 1\nhead 1\ntape 0 1\n",
    "halted 1\nsteps 1\nhead anywhere\ntape 0 1\n",
    "halted 1\nsteps 1\nhead 1\ntape 0\n",
    "halted 1\nsteps 1\nhead 1\ntape origin 1\n",
    "halted 1\nsteps 1\nhead 1\ntape 0 102\n",
    "halted 1\nsteps 1\nhead 1\ntape 0 1\nextra field\n",
])
def test_incomplete_or_invalid_native_output_is_an_error(tmp_path, monkeypatch, output):
    monkeypatch.setattr(native, "native_path", Mock(return_value=native.EXE))
    monkeypatch.setattr(native.subprocess, "run", Mock(return_value=subprocess.CompletedProcess([], 0, output, "")))
    with pytest.raises(RuntimeError, match="invalid tmrun output.*rebuild the native simulator"):
        native.run(str(tmp_path / "input.tm"), 10)
