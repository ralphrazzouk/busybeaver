"""Compile NQL sources with O'Rear's compiler (resources/metamath-turing-machines)."""

from __future__ import annotations

import os
import subprocess
import sys

from .nqltm import NqlMachine
from .repo import NQL_COMPILER, SCRATCH


def compile_text(src: str, tm_path: str) -> NqlMachine:
    """Compile NQL source text to `tm_path` (a sibling .nql is written too). Returns the loaded machine."""
    os.makedirs(os.path.dirname(os.path.abspath(tm_path)), exist_ok=True)
    nql_path = os.path.splitext(tm_path)[0] + ".nql"
    with open(nql_path, "w", encoding="utf-8") as f:
        f.write(src)
    with open(tm_path, "w", encoding="utf-8") as out:
        r = subprocess.run([sys.executable, NQL_COMPILER, "--print-tm", nql_path],
                           stdout=out, stderr=subprocess.PIPE, text=True)
    if r.returncode != 0:
        tail = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else "compiler error"
        raise RuntimeError(f"NQL compile failed for {nql_path}: {tail}")
    return NqlMachine.load(tm_path)


def compile_file(nql_path: str, tm_path: str) -> NqlMachine:
    with open(nql_path, encoding="utf-8") as f:
        return compile_text(f.read(), tm_path)


def state_count(src: str, tag: str = "tmp") -> int:
    """Compile to scratch and return the state count (for exploring formulations)."""
    m = compile_text(src, os.path.join(SCRATCH, f"{tag}.tm"))
    return m.states
