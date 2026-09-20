# Lemoine's conjecture

Every odd n > 5 is p + 2q with p and q prime (Lemoine 1895; Levy's conjecture). Π₁: a counterexample is an odd n with no such pair. See `problem.yaml` for placements.

## Result — 2026-09

**Current smallest verified two-symbol placement: 29 states.** [hand_lemoine_next.py](hand_lemoine_next.py) invokes [tools/hand_next.py](../../tools/hand_next.py) to generate [machines/lemoine_next29.tm](machines/lemoine_next29.tm). Two changes to the 31 below: the prime exit steps straight into `g0` (whose 1-row starts the test of `q` and whose 0-row, the blank beyond `q`, starts NEXT), removing the `PR` state; and NEXT is the iterated inverse of the failure action, `(p, q) → (p + 2, q − 1)` until `q` is exhausted, then two cells and the `CL`/`F2`/`F3` tail give `1^(n−2) 0 11`, replacing the seven-state double copy by six states (`Z1 Z2 U1 U2 V U3`, `Z1`/`CR` merged). Boot: 34 steps from `U2`. The proof `BBRank.Lemoine29.halts_iff_not_lemoine` in [lean/BBRank/Lemoine29/Halts.lean](../../lean/BBRank/Lemoine29/Halts.lean) proves the unfail loop by induction on `q` and reuses the 31's statement and search. Design notes: [DESIGN_next.md](DESIGN_next.md); tests `tests/test_lemoine_next.py`, `tests/test_lemoine29_lean_table.py`.

### Predecessor

**Current smallest verified two-symbol placement: 31 states.** [hand_lemoine.py](hand_lemoine.py) invokes [tools/hand.py](../../tools/hand.py) to generate [machines/lemoine_hand31.tm](machines/lemoine_hand31.tm). The complete blank-tape equivalence is `BBRank.Lemoine31.halts_iff_not_lemoine` in [lean/BBRank/Lemoine31/Halts.lean](../../lean/BBRank/Lemoine31/Halts.lean): the actual machine halts iff some odd $n > 5$ is not $p + 2q$ with $p, q$ prime. This verifies the encoding, not Lemoine's conjecture or minimality of the state count.

The design is Goldbach's sibling: the 18-state primality gadget of Leng's 25-state Goldbach machine tests two blocks `1^p 0 1^q` in turn. Which block was tested is read from the tape at the gadget's exits (the cell beyond the block's right separator after a prime, the cell beyond its left neighbour after a composite), so a single gadget serves both. Failure moves the separator left and erases p's first cell (q += 1, p −= 2; p was 1 means every q failed: halt). Success copies q destructively onto p's left end, twice, and sets q := 2 through the failure action. 32 states as designed, one pair of half-used states merged; the 29-step boot was found by [tools/boot_search.py](../../tools/boot_search.py) over one gadget row the test never reads. The generator reads the pinned `goldbach_tm` checkout (see the [root README](../../README.md#code)); checking the stored table and the Lean proof does not.

The Lean development reuses the `Legendre29` pointer and trial-division lemmas with the Lemoine exits (`Trial.lean`, `Prime.lean`: the prime exit steps right into `PR`, the composite exit scans left into `CL`; both paths are stated from `g1` so that the `q` test entered from `PR` shares them), proves the two composite continuations and both halts (`Outer.lean`), the destructive copy by induction on `q`'s cells, and the per-`n` pair search by induction on `(p − 1)/2` (`Search.lean`), with a 37-step boot certificate to `n = 7`.

### Reproduce and check

```sh
python problems/lemoine/hand_lemoine.py            # regenerate the table (needs resources/goldbach_tm)
python -m pytest tests/test_hand_primes.py         # exact table, Lean table, boot, candidate order, seeded answers
python -m bb.check lemoine                         # 2·10⁹ blank-tape steps without a halt (native)
python problems/lemoine/reference.py 301           # the machine's order against the statement as written
```

From `lean/`, check the proof and the shared axiom guard (`propext`, `Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`):

```sh
lake build BBRank.Lemoine31.Halts
lake build BBRank.Verified
```

## Files

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: the machine's order of tested blocks per n, the representation it finds, and the statement as written |
| `hand_lemoine.py` | regenerates the 31-state table through `tools/hand.py lemoine` |
| `machines/lemoine_hand31.tm` | the machine |
