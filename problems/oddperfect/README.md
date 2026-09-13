# No odd perfect number

No odd n equals the sum of its proper divisors. Π₁: a counterexample is an odd perfect number. See `problem.yaml` for placements.

## Latest result — 2026-09-13

**Current smallest verified two-symbol placement: 29 states.** [hand_oddperfect29.py](hand_oddperfect29.py) reproduces [machines/oddperfect_hand29.tm](machines/oddperfect_hand29.tm) from the retained [30-state table](machines/oddperfect_hand30.tm). The complete blank-tape equivalence is `BBRank.OddPerfect29.halts_iff_exists_odd_natPerfect` in [lean/BBRank/OddPerfect29/Halts.lean](../../lean/BBRank/OddPerfect29/Halts.lean): the actual machine halts iff there exists an odd n satisfying mathlib's `Nat.Perfect`. This verifies the encoding, not the nonexistence conjecture or minimality of the state count.

The 29-state reduction contracts the divisible exit and shares marker-installation routing, removing `STEP` from the 30-state machine. Its arithmetic is **odd-only**: even physical span M represents n = M − 1, the budget starts at M, and only odd proper divisors are subtracted with saturation. The final residual is max(0, 2n + 1 − σ(n)); exactly one accepts. A capacity marker supports copy-free rebuilding even after saturation. The actual-table proof covers all divisor phases, both reset reroutings, the 40-step boot to candidate 3, the harmless omission of 1, and positive progress.

The **30-, 34-, and 43-state predecessors remain verified**, with endpoints [OddPerfect30/Halts.lean](../../lean/BBRank/OddPerfect30/Halts.lean), [OddPerfect34/Halts.lean](../../lean/BBRank/OddPerfect34/Halts.lean), and [OddPerfect43/Halts.lean](../../lean/BBRank/OddPerfect43/Halts.lean). Their generators are [hand_oddperfect30.py](hand_oddperfect30.py), [hand_oddperfect34.py](hand_oddperfect34.py), and [hand_oddperfect.py](hand_oddperfect.py). **Current smallest verified compiler output: 96 states**, from [oddperfect96_tme.py](oddperfect96_tme.py), stored in [machines/oddperfect96_tme.tm](machines/oddperfect96_tme.tm), with proof [lean/BBRank/OddPerfect96/Refine96.lean](../../lean/BBRank/OddPerfect96/Refine96.lean). The 116- and 121-state compiler proofs also remain verified; see [problem.yaml](problem.yaml).

### Reproduce and check

From the repository root, after the Python setup in the [root README](../../README.md#reproducing):

```sh
python problems/oddperfect/hand_oddperfect29.py
python -m pytest tests/test_oddperfect29.py tests/test_oddperfect30.py tests/test_tm_to_lean.py
```

The generator writes the 29-state artifact. Its tests check exact reproduction, arbitrary local shortcut contexts, odd divisor-sum rounds, valid adjusted budgets that reach the real halt, reset tapes/timing, and boot. **6 and 28 are not native arithmetic fixtures for the current 29-state machine**: its shared seed contract requires odd n ≥ 3. Those even perfect numbers belong to the plain reference and older/general-domain machines or altered compiler rigs, not to an even-input guarantee for OddPerfect29. The larger saturation cases and 57,870,221-transition candidate-199 Rust endpoint recorded in metadata are separate experiments, not claims that this small pytest command reruns them.

To regenerate and run the separate 96-state compiler rigs, install the pinned/patched TMBuilder from the [root instructions](../../README.md#code), then run:

```sh
python problems/oddperfect/oddperfect96_tme.py
python problems/oddperfect/oddperfect96_tme.py --check
```

Those stride-one variants deliberately search even candidates and halt at 6 and 28; their budgets can reach tens of billions of transitions. From `lean/`, check the current proof and the shared axiom guard:

```sh
lake build BBRank.OddPerfect29.Halts
lake build BBRank.Verified
```

[BBRank/Verified.lean](../../lean/BBRank/Verified.lean) guards the endpoint's dependencies: `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`; native evaluation remains part of the trust boundary.

## Historical implementations and reference

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: divisor sum by trial division; self-checks (even perfect numbers 6, 28, 496; sum-4 rig value 9) |
| `oddperfect_tme.py` | historical verified 2-symbol compiler output: 121 states, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs variants comparing the divisor sum with constants (1 → n = 3, 4 → n = 9, 2 → no halt within budget) and the real machine (no halt) |
| `oddperfect.nql` | the earlier NQL program (351 states); rigs in `problem.yaml` |
| `machines/oddperfect_tme.tm`, `machines/oddperfect.tm` | the compiled machines |
