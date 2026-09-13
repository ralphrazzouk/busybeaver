# Brocard's problem

n! + 1 = m² only for n = 4, 5, 7. Π₁: a counterexample is an n ≥ 8 with n! + 1 a perfect square. See `problem.yaml` for placements.

## Latest result — 2026-09-13

**Current smallest verified two-symbol placement: 51 states.** [hand_brocard51.py](hand_brocard51.py) reproduces [machines/brocard_hand51.tm](machines/brocard_hand51.tm). The complete blank-tape equivalence is `BBRank.Brocard51.halts_iff_not_brocard` in [lean/BBRank/Brocard51/Main.lean](../../lean/BBRank/Brocard51/Main.lean): the actual machine halts iff some n ≥ 8 has n! + 1 = m². This verifies the encoding, not the conjecture or minimality of the state count.

**The 50-state predecessor is withdrawn, not a smaller bound.** Its archived table [machines/brocard_hand50.tm](machines/brocard_hand50.tm) is the generator's input and remains a regression fixture. [lean/BBRank/Brocard50/EarlyRounds.lean](../../lean/BBRank/Brocard50/EarlyRounds.lean) proves `blank_reaches_bad_reset`: the old overshoot path is reached after (n, F) = (6, 720) and corrupts the factorial layout. The repair redirects both `HD`/`HE` overshoot exits through the added `RECOVER_Q` state, restoring Q and the travelling hole before multiplication. The 51-state proof covers the actual repaired table, factorial preservation, square testing, the n ≥ 8 guard, boot, and positive-time progress.

**Current smallest verified compiler output: 98 states**, from [brocard98_tme.py](brocard98_tme.py), stored in [machines/brocard98_tme.tm](machines/brocard98_tme.tm), with proof [lean/BBRank/Brocard98/Refine98.lean](../../lean/BBRank/Brocard98/Refine98.lean). Unlike the hand machine's n ≥ 8 guard, this program halts on the fourth square hit; the three earlier hits are n = 4, 5, 7. The verified 114-state compiler output and claimed 323-state NQL output remain historical artifacts in [problem.yaml](problem.yaml).

### Reproduce and check

From the repository root, after the Python setup in the [root README](../../README.md#reproducing):

```sh
python problems/brocard/hand_brocard51.py
python -m pytest tests/test_brocard51.py tests/test_tm_to_lean.py
```

The generator writes the 51-state artifact; the tests rebuild it in memory, check the exact two-exit repair and retained failed table, and compare the verified Lean tables with their `.tm` artifacts. To regenerate and run the separate 98-state compiler rigs, install the pinned/patched TMBuilder from the [root instructions](../../README.md#code), then run:

```sh
python problems/brocard/brocard98_tme.py
python problems/brocard/brocard98_tme.py --check
```

The compiler rigs can use tens of billions of transitions; they are finite checks, not proofs. From `lean/`, check the current proof and the shared axiom guard:

```sh
lake build BBRank.Brocard51.Main
lake build BBRank.Verified
```

[BBRank/Verified.lean](../../lean/BBRank/Verified.lean) guards the endpoint's dependencies: `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`; native evaluation remains part of the trust boundary.

## Historical implementations and reference

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: f = n! incrementally, square test by subtracting consecutive odd numbers; self-checks against `isqrt` |
| `brocard_tme.py` | historical verified 2-symbol compiler output: 114 states, the program compiled with Wade's TMBuilder via `bb.tme`; `--check` runs rigged variants that test from n = 4 / n = 5 (halt on 25 / 121) and the real machine (no halt) |
| `brocard.nql` | the earlier NQL program (323 states); rigs in `problem.yaml` |
| `machines/brocard_tme.tm`, `machines/brocard.tm` | the compiled machines |
