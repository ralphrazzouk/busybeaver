# Giuga's conjecture

No composite `n >= 2` satisfies `sum(a^(n-1), a=1..n-1) == -1 (mod n)`. Primes satisfy the congruence. A counterexample is finite, so a search machine can halt exactly when one is found.

## Result — 2026-09-16

**Current smallest verified two-symbol placement: 82 states.** [hand_giuga_next.py](hand_giuga_next.py) generates [machines/giuga_next82.tm](machines/giuga_next82.tm): the 83-state table below with `g1 → g9` (in every reachable configuration `g1` is read only on 1, since the smallest divisor the primality core sees is 2, and `g9` only on 0) and the boot row `g0/0 = 1 R REJ_ERASE`, which joins the 83's blank run within 8 steps; the first clean divisor entry is at step 29. The proof `BBRank.Giuga82.halts_iff_not_giuga` in [lean/BBRank/Giuga82/Statement.lean](../../lean/BBRank/Giuga82/Statement.lean) is the Giuga83 development renumbered, with `composite_run` for blocks of length at least 2 and the arithmetic imported unchanged. Tests `tests/test_giuga_next.py`, `tests/test_giuga82_lean_table.py`.

### Predecessor

**Verified two-symbol blank-tape machine: 83 states**, built independently by [hand_giuga.py](hand_giuga.py) into [machines/giuga_hand.tm](machines/giuga_hand.tm). The verified table is unchanged from the tested construction. It removes **104 states (55.6%)** from the preserved 187-state compiled predecessor and meets the requested `<=93` target. The source also exposes the 93-state design before its explicit transition-sharing reductions.

The hand machine divides by descending candidate divisors, invokes the embedded 18-state primality gadget only on divisors, and checks **both** `p | (n/p - 1)` and `(p-1) | (n/p - 1)` for every prime divisor. The first condition forces squarefreeness; the second is equivalent to `(p-1) | (n-1)`. Prime `n` is explicitly rejected. Ordinary Giuga numbers are insufficient: **30 passes their condition but fails Korselt and has power-sum residue 15, not 29**.

**Status: verified.** The full conventional power-sum halting equivalence is proved for the actual 83-state table, not just an abstract algorithm or the divisor criterion. The endpoint is `BBRank.Giuga83.halts_iff_not_giuga` in [Statement.lean](../../lean/BBRank/Giuga83/Statement.lean):

```lean
Multi.Halts M83.machine (by decide : 0 < 83) ↔ ¬ BBRank.Giuga.GiugaConjecture
```

`nonhalts_iff_giuga` proves the converse nonhalting formulation. This verifies the machine's correspondence to the conjecture; it does not resolve the conjecture or produce a counterexample.

### Formal verification

[Giuga83](../../lean/BBRank/Giuga83/README.md) proves the exact 24-step boot, unbounded primality and division, both modular tests, `q=1` prime rejection, scratch cleanup, every candidate `n=2,3,...`, and positive progress ruling out hidden halts between checkpoints. The actual shared-state overlays are handled symbolically at their required input symbols, rather than justified by sampled non-reachability. [Arithmetic.lean](../../lean/BBRank/Giuga/Arithmetic.lean) proves the divisor criterion equivalent to the power-sum congruence, including squarefreeness and both divisor conditions. Its `PowerSum` uses `range n`; for `n >= 2`, the extra zero term vanishes, giving the conventional sum from `1` to `n-1`.

The proof uses `Core.Multi`'s infinite tape and the same halting event as the stored table. `Multi` has no post-halt configuration: the stored `0 R HALT` instruction's final write/move is not asserted as a proved simulator endpoint. The full machine theorem uses only `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`; native decisions are confined to table certificates and the 24-step boot, including its strict prefixes. The arithmetic proof uses only the first three axioms, with no native arithmetic oracle, custom axioms, or admitted proofs.

Build from `lean/` with the pinned Lean `4.14.0-rc2`:

```sh
lake build BBRank.Giuga83.Statement BBRank.Giuga83.Check BBRank.Giuga.ArithmeticCheck
```

See [DESIGN.md](DESIGN.md) for tape contracts, proof modules, state reductions, and historical finite coverage.

### Historical measured execution — 2026-09-16

These finite measurements are retained alongside the proof; they are not its justification and were not rerun for the documentation/status update.

| Test | Result |
|---|---|
| Actual blank boot | Clean `n=2,d=2` at **24 steps** |
| Actual blank sequence | Every candidate **2 through 80** completed in order; next-source checkpoint at **14,092,112 steps**, also matched by the native simulator |
| Actual table, native run | **2,000,000,000 steps**, no halt; no transient candidate decode claimed |
| Diagnostic: admit primes | Halts in **133 steps**, endpoint decodes to **n=2** |
| Diagnostic: omit Korselt | Halts in **362,859 steps**, endpoint decodes to **n=30**; this variant is **not** the conjecture machine |

The Giuga-specific tests reproduce the exact emitted table, exercise arbitrary small division and modular inputs, check both success and failure paths and full scratch cleanup, compare the raw and reduced tables, compare divisor arithmetic with actual power sums, and run independent Python/native simulations. A timeout or exhausted step budget is not counted as a successful arithmetic outcome.

```sh
python problems/giuga/hand_giuga.py
python -m pytest tests/test_giuga_hand.py -q -s
python problems/giuga/reference.py 120
```

Native agreement tests use an existing current simulator, otherwise skip explicitly; they do not build or modify shared tools. The extra long-run command on this Windows checkout was:

```sh
tools/tmrun/tmrun.exe problems/giuga/machines/giuga_hand.tm 2000000000
```

### Preserved predecessor

[giuga_tme.py](giuga_tme.py) and [machines/giuga_tme.tm](machines/giuga_tme.tm) remain byte-for-byte unchanged at **187 states**. Their old rigs were not rerun here, and the previous transient `n=8` decoding claim is not treated as current evidence. Compiled register decoding needs the actual register allocation, including automatic scratch such as `nop`, and a valid decoding checkpoint. The new machine uses neither the compiler nor that decoder.

| File | Role |
|---|---|
| `hand_giuga.py` | Independent 93-state design and explicit reduction to 83 states; diagnostic variants |
| `machines/giuga_hand.tm` | Exact 83-state, two-symbol blank-entry table |
| `reference.py` | Independent modular power sums, prime factors, and correct divisor criterion |
| `DESIGN.md` | Arithmetic rationale, local tape contracts, proof structure, state accounting, historical measured runs, scope |
| `problem.yaml` | Verified `hand-83` and tested `tme-187` placements retained |
| `../../lean/BBRank/Giuga83/Statement.lean` | Full actual-table halting/nonhalting equivalence for the conventional power-sum conjecture |
| `../../lean/BBRank/Giuga/Arithmetic.lean` | Unbounded divisor-criterion/power-sum equivalence |
| `../../tests/test_giuga_lean_table.py` | Exact stored-table/Lean correspondence |
| `../../tests/test_giuga_hand.py` | Exact-table, arithmetic, reset, sequence, rig, overlay, and native tests |
| `giuga_tme.py`, `machines/giuga_tme.tm` | Preserved compiled predecessor |
