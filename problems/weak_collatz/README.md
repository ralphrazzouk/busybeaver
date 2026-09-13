# Weak Collatz conjecture

The 3x+1 map has no cycle other than 1 → 4 → 2 → 1. Π₁: a counterexample is an (n, k) whose k-step orbit returns to n, with n ≥ 5. See `problem.yaml` for placements.

## Latest result — 2026-09-13

**Current smallest verified two-symbol placement: 43 states.** [hand_weak_collatz43.py](hand_weak_collatz43.py) reproduces [machines/weak_collatz_hand43.tm](machines/weak_collatz_hand43.tm). The complete blank-tape equivalence is `BBRank.WeakCollatz43.halts_iff_not_weakCollatz` in [lean/BBRank/WeakCollatz43/Halts.lean](../../lean/BBRank/WeakCollatz43/Halts.lean). It concerns the cycle-only conjecture for the ordinary 3x+1 map, not termination of every Collatz orbit. This verifies the encoding, not the conjecture or minimality of the state count.

The machine uses the shortcut map T(v) = v/2 for even v and (3v + 1)/2 for odd v. A persistent capacity marker eliminates the N-to-C copy, and shared scans reduce the state count. The 213-step blank boot passes through a bounded preliminary round at n = 2 and reaches fresh n = 3. **Each fresh round n compares the first n − 1 positive-time shortcut iterates with n, then performs one additional uncompared guard evaluation before resetting.** Equality on that guard does not halt. [WeakCollatz43/Cycle.lean](../../lean/BBRank/WeakCollatz43/Cycle.lean) supplies the stronger completeness argument: a nontrivial positive shortcut cycle avoids 1 and 2, so its minimal period is at most its maximum minus two. The older n-step bound alone is not the proof for this table.

The **51-state predecessor remains verified**, with generator [hand_weak_collatz.py](hand_weak_collatz.py), artifact [machines/weak_collatz_hand51.tm](machines/weak_collatz_hand51.tm), and proof [WeakCollatz51/Halts.lean](../../lean/BBRank/WeakCollatz51/Halts.lean); it uses n + 2 steps per round. **Current smallest verified compiler output: 101 states**, from [weak_collatz101_tme.py](weak_collatz101_tme.py), stored in [machines/weak_collatz101_tme.tm](machines/weak_collatz101_tme.tm), with proof [lean/BBRank/WeakCollatz/Refine101.lean](../../lean/BBRank/WeakCollatz/Refine101.lean); that separate program compares n shortcut steps per round. Both 43 and 101 are below the cited unverified 124-state machine of Stérin. See [problem.yaml](problem.yaml) for the placement history.

### Reproduce and check

From the repository root, after the Python setup in the [root README](../../README.md#reproducing):

```sh
python problems/weak_collatz/hand_weak_collatz43.py
python -m pytest tests/test_weakcollatz43.py tests/test_tm_to_lean.py
```

The generator writes the 43-state artifact. The tests check exact reproduction, positive-value arithmetic and comparisons, full resets, last-permitted hits, ignored guard equality, the exact boot, and blank rounds n = 3..15. Seeded halt fixtures exercise control paths; they are not nontrivial cycles reached from blank. The 41,539-case campaign and the Rust/Python round-40 endpoint after 4,402,930 transitions recorded in metadata are separate larger checks.

To regenerate and run the separate 101-state compiler rigs, install the pinned/patched TMBuilder from the [root instructions](../../README.md#code), then run:

```sh
python problems/weak_collatz/weak_collatz101_tme.py
python problems/weak_collatz/weak_collatz101_tme.py --check
```

The compiler rigs can use tens of billions of transitions. From `lean/`, check the current proof and the shared axiom guard:

```sh
lake build BBRank.WeakCollatz43.Halts
lake build BBRank.Verified
```

[BBRank/Verified.lean](../../lean/BBRank/Verified.lean) guards the endpoint's dependencies: `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`; native evaluation remains part of the trust boundary.

## Historical comparison and implementation

At the 141-state stage, this rung did not beat Stérin's unverified 124-state machine: the ratio was 1.14×. That comparison is historical, not the current best result. The old bound probe reused the comparison scratch as a label neighbour, so its halt was not evidence about the intended orbits; the 101-state replacement has separate corrected rigs.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python, with the machine's own form of the map (halve and test parity in one pass; 3v+1 read off the half); self-checks against 3x+1 on 1..4999 |
| `weak_collatz_tme.py` | historical compiler output (141 states) via `bb.tme`; `--check` runs the three start-point rigs for the known cycle and the invalid bound probe described above |
| `machines/weak_collatz_tme.tm` | the historical 141-state artifact |
