"""Run a machine with the native simulator when it is available, else in Python.

`tools/tmrun/tmrun.rs` executes the same `.tm` files in an optimized Rust loop. Several checks need 10⁹–10¹¹ steps, so using the native backend can make a large difference; throughput depends on the machine, tape growth, output size, and hardware.

A missing or older-than-source binary is built when `rustc` is present. Otherwise execution falls back to `NqlMachine.run_fast`; a known-stale executable is never used. `check_agreement` compares both backends when native execution is available. The optional `run` timeout limits only the native simulation subprocess, not compilation or Python fallback.
"""

from __future__ import annotations

import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile

from .repo import ROOT

SRC = os.path.join(ROOT, "tools", "tmrun", "tmrun.rs")
EXE = os.path.join(ROOT, "tools", "tmrun", "tmrun.exe" if os.name == "nt" else "tmrun")

_state: dict = {}


def _file_stamp(path: str) -> tuple[int, int] | None:
    try:
        info = os.stat(path)
    except OSError:
        return None
    return (info.st_mtime_ns, info.st_size) if stat.S_ISREG(info.st_mode) else None


def native_path() -> str | None:
    """Return a usable binary, rebuilding missing/stale ones; None means Python fallback.

    Cache decisions only while source and executable metadata are unchanged, so a source edit or binary replacement is noticed even in a long-lived process. Compilation has its own 300-second limit.
    """
    source, executable = _file_stamp(SRC), _file_stamp(EXE)
    key = (SRC, source, EXE, executable)
    if _state.get("key") == key:
        return _state["path"]
    path = None
    if executable and executable[1] > 0 and (source is None or executable[0] >= source[0]):
        path = EXE
    else:
        compiler = shutil.which("rustc")
        if compiler and source is not None:
            try:
                # Never let a failed build overwrite the binary with a newer, partial output.
                with tempfile.TemporaryDirectory(prefix=".tmrun-build-", dir=os.path.dirname(EXE)) as directory:
                    built = os.path.join(directory, os.path.basename(EXE))
                    subprocess.run([compiler, "-O", "-o", built, SRC], check=True, capture_output=True,
                                   cwd=os.path.dirname(SRC), timeout=300)
                    output = _file_stamp(built)
                    if output is None or output[1] == 0:
                        raise OSError("rustc did not produce a nonempty executable")
                    if _file_stamp(SRC) != source:
                        raise OSError("simulator source changed during compilation; retry the build")
                    os.replace(built, EXE)
                    path = EXE
            except (OSError, subprocess.SubprocessError) as exc:
                print(f"  (native simulator unavailable: {exc}; falling back to Python)", file=sys.stderr)
        elif executable:
            print("  (native simulator is stale or empty; install rustc to rebuild it; falling back to Python)", file=sys.stderr)
    _state.update(key=(SRC, source, EXE, _file_stamp(EXE)), path=path)
    return path


def run(path: str, max_steps: int, timeout: int | None = None):
    """Run `path` from blank tape; return (halted, steps, cells dict, head).

    `timeout` applies only to the native simulation subprocess. Python fallback is step-bounded but has no wall-clock timeout; compilation uses a separate 300-second limit. Invalid or incomplete native output raises RuntimeError, never an invented blank tape.
    """
    exe = native_path()
    if exe is None:
        from .nqltm import NqlMachine
        return NqlMachine.load(path).run_fast(max_steps)
    out = subprocess.run([exe, path, str(int(max_steps))], capture_output=True, text=True,
                         check=False, timeout=timeout)
    if out.returncode != 0:
        raise RuntimeError(f"tmrun failed on {path}: {out.stderr.strip()}")
    try:
        fields = {}
        if not out.stdout.endswith("\n"):
            raise ValueError("incomplete response")
        for line in out.stdout.splitlines():
            key, separator, value = line.partition(" ")
            if not separator or key in fields:
                raise ValueError("malformed or duplicate field")
            fields[key] = value
        if set(fields) != {"halted", "steps", "head", "tape"}:
            raise ValueError("expected halted, steps, head, and tape fields")
        if fields["halted"] not in ("0", "1"):
            raise ValueError("halted must be 0 or 1")
        if not re.fullmatch(r"[0-9]+", fields["steps"]) or not re.fullmatch(r"-?[0-9]+", fields["head"]):
            raise ValueError("invalid step count or head")
        steps = int(fields["steps"])
        halted = fields["halted"] == "1"
        if not 0 <= steps <= max_steps or (not halted and steps != max_steps):
            raise ValueError("step count does not match the requested budget")
        lo, separator, bits = fields["tape"].partition(" ")
        if not separator or not re.fullmatch(r"-?[0-9]+", lo) or not re.fullmatch(r"[01]*", bits):
            raise ValueError("expected tape <origin> <binary digits>, with digits empty only for blank tape")
        origin = int(lo)
    except ValueError as exc:
        raise RuntimeError(f"invalid tmrun output for {path}: {exc}; rebuild the native simulator") from exc
    cells = {origin + i: 1 for i, ch in enumerate(bits) if ch == "1"}
    return halted, steps, cells, int(fields["head"])


def check_agreement(path: str, steps: int = 2_000_000) -> bool:
    """The native run and the Python run must agree on halting, step count, tape and head."""
    from .nqltm import NqlMachine

    if native_path() is None:
        return True
    a = run(path, steps)
    b = NqlMachine.load(path).run_fast(steps)
    return a[0] == b[0] and a[1] == b[1] and a[2] == b[2] and a[3] == b[3]
