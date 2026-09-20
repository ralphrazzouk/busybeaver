# Legendre's conjecture

For every n ≥ 1 there is a prime strictly between n² and (n+1)². Π₁: a counterexample is an interval with no prime. See `problem.yaml` for placements.

## Latest result — 2026-09-13

**Current smallest verified two-symbol placement: 26 states.** [hand_legendre_next.py](hand_legendre_next.py) invokes [tools/hand_next_primes.py](../../tools/hand_next_primes.py) to generate [machines/legendre_next26.tm](machines/legendre_next26.tm): the 29-state table below with `g1 → g9`, `g2 → H6` (states read only on 1 merged with states read only on 0; the merged rows are the primality core's tests of the blocks 1 and 2, dead once the search has passed 3) and `H5 → g19` (identical rows), and a new 64-step boot from `g18` that tests the prime 3 on its way to the $n = 2$ interval. From the boot on it runs step for step with the 29. The proof `BBRank.Legendre26.halts_iff_not_legendre` in [lean/BBRank/Legendre26/Halts.lean](../../lean/BBRank/Legendre26/Halts.lean) is the Legendre29 development on the renamed indices, with the gadget lemmas stated for blocks of length at least 3 and the $n = 1$ interval proved good separately. Design notes: [DESIGN_next.md](DESIGN_next.md); tests `tests/test_primes_next.py`, `tests/test_legendre26_lean_table.py`.

### Predecessor

**Current smallest verified two-symbol placement: 29 states.** [hand_legendre.py](hand_legendre.py) invokes [tools/hand.py](../../tools/hand.py) to generate [machines/legendre_hand29.tm](machines/legendre_hand29.tm). The complete blank-tape equivalence is `BBRank.Legendre29.halts_iff_not_legendre` in [lean/BBRank/Legendre29/Halts.lean](../../lean/BBRank/Legendre29/Halts.lean): the actual machine halts iff an interval between consecutive positive squares contains no prime. This verifies the encoding, not Legendre's conjecture or minimality of the state count.

The design adapts the 18-state primality gadget from Leng's 25-state Goldbach machine and adds separator updates and a travelling-hole double copy for interval advancement. The proof covers the modified gadget, both prime and composite paths, the 19-step blank boot, every interval, and positive-time progress. The generator reads `resources/goldbach_tm/GoldbachTm/Tm25/TuringMachine25.lean` at the revision pinned in the [root README](../../README.md#code); regeneration needs that checkout, but checking the stored table and Lean proof does not. This incorporated gadget has upstream provenance, not just a comparison role; see [THIRD_PARTY_NOTICES.md](../../THIRD_PARTY_NOTICES.md).

**Current smallest verified compiler output: 97 states**, from [legendre97_tme.py](legendre97_tme.py), stored in [machines/legendre97_tme.tm](machines/legendre97_tme.tm), with proof [lean/BBRank/Legendre97/Refine97.lean](../../lean/BBRank/Legendre97/Refine97.lean). It uses flag-free trial division and leaves the candidate loop as soon as a prime is found. The verified 129-state compiler output and claimed 460-state NQL output remain historical artifacts in [problem.yaml](problem.yaml).

### Reproduce and check

From the repository root, after the Python setup in the [root README](../../README.md#reproducing), regenerate with the pinned `goldbach_tm` checkout present:

```sh
python problems/legendre/hand_legendre.py
```

This wrapper is equivalent to `python tools/hand.py legendre` and writes the 29-state artifact. The resource-free checks below validate metadata counts and compare the stored 29-state Lean table with the `.tm` artifact; they are not a rerun of the historical seeded interval experiments:

```sh
python -m pytest tests/test_artifacts.py tests/test_tm_to_lean.py
```

To regenerate and run the separate 97-state compiler rigs, install the pinned/patched TMBuilder from the root instructions, then run:

```sh
python problems/legendre/legendre97_tme.py
python problems/legendre/legendre97_tme.py --check
```

The compiler rigs can use tens of billions of transitions; they test fixed candidate-count variants and decoded round invariants. From `lean/`, check the current proof and the shared axiom guard:

```sh
lake build BBRank.Legendre29.Halts
lake build BBRank.Verified
```

[BBRank/Verified.lean](../../lean/BBRank/Verified.lean) guards the endpoint's dependencies: `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`; native evaluation remains part of the trust boundary.

## Historical implementations and reference

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: a running candidate counter (2n candidates per interval, then skip the square), primality by trial division; self-checks |
| `legendre_tme.py` | historical verified 2-symbol compiler output: 129 states, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs probe variants (halt after the n = 2 / n = 3 interval) and the real machine (no halt) |
| `legendre.nql` | the earlier NQL program (460 states); rigs in `problem.yaml` |
| `machines/legendre_tme.tm`, `machines/legendre.tm` | the compiled machines |
