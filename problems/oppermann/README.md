# Oppermann's conjecture

For every n ≥ 2 there is a prime strictly between n² − n and n² and one strictly between n² and n² + n. Π₁: a counterexample is a half-interval with no prime. See `problem.yaml` for placements.

## Result — 2026-09

**Current smallest verified two-symbol placement: 28 states.** [hand_oppermann_next.py](hand_oppermann_next.py) invokes [tools/hand_next_primes.py](../../tools/hand_next_primes.py) to generate [machines/oppermann_next28.tm](machines/oppermann_next28.tm): the 29-state table below with `g1 → g9` (read only on 1 and only on 0 respectively in every reachable configuration) and a new 57-step boot from `g18` through the freed rows `g0/0`, `g2/0` to the $k = 4$ interval. The proof `BBRank.Oppermann28.halts_iff_not_oppermann` in [lean/BBRank/Oppermann28/Halts.lean](../../lean/BBRank/Oppermann28/Halts.lean) is the Oppermann29 development on the renamed indices with the quarter-square statement imported unchanged. A 27-state design exists (`H5` turning through `g2`) but no blank-tape boot for it was found within 6000 steps. Design notes: [DESIGN_next.md](DESIGN_next.md); tests `tests/test_primes_next.py`, `tests/test_oppermann28_lean_table.py`.

### Predecessor

**Current smallest verified two-symbol placement: 29 states.** [hand_oppermann.py](hand_oppermann.py) invokes [tools/hand.py](../../tools/hand.py) to generate [machines/oppermann_hand29.tm](machines/oppermann_hand29.tm). The complete blank-tape equivalence is `BBRank.Oppermann29.halts_iff_not_oppermann` in [lean/BBRank/Oppermann29/Halts.lean](../../lean/BBRank/Oppermann29/Halts.lean): the actual machine halts iff some half-interval $(n^2-n, n^2)$ or $(n^2, n^2+n)$ with $n \ge 2$ contains no prime. This verifies the encoding, not Oppermann's conjecture or minimality of the state count.

The design is Legendre's 29-state machine (the 18-state primality gadget of Leng's 25-state Goldbach machine, separator updates, travelling-hole copy) with one change in the copy: one cell appended per two cells of the left block instead of two per cell, so the candidate count of the next interval is ⌊L/2⌋ with L growing by one per interval. Legendre's second-append state goes away and a hole-advance state comes in; the count stays at 29. The 24-step boot from the blank tape was found by [tools/boot_search.py](../../tools/boot_search.py) over the two gadget rows the test never reads. The generator reads the pinned `goldbach_tm` checkout (see the [root README](../../README.md#code)); checking the stored table and the Lean proof does not.

The Lean development ports `Legendre29` (gadget pointers, trial division, prime and composite exits) and adds the half-rate copy loop (`Outer.lean`, induction on the number of holes), the quarter-square arithmetic (`Statement.lean`: $\lfloor k^2/4\rfloor$, the correspondence with both half-intervals of every $n \ge 2$, compositeness of every left end from $k = 4$), and a 51-step boot certificate to the interval $k = 4$; the interval $k = 3$, which the boot passes by finding the prime 2 before 3, is proved good separately.

### Reproduce and check

```sh
python problems/oppermann/hand_oppermann.py        # regenerate the table (needs resources/goldbach_tm)
python -m pytest tests/test_hand_primes.py         # exact table, Lean table, boot, candidate walk, seeded answers
python -m bb.check oppermann                       # 2·10⁹ blank-tape steps without a halt (native)
python problems/oppermann/reference.py 60          # the quarter-square walk against the statement as written
```

From `lean/`, check the proof and the shared axiom guard (`propext`, `Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`):

```sh
lake build BBRank.Oppermann29.Halts
lake build BBRank.Verified
```

## Files

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: a running candidate counter over the quarter-square intervals, primality by trial division; checks the walk against both half-intervals of every n |
| `hand_oppermann.py` | regenerates the 29-state table through `tools/hand.py oppermann` |
| `machines/oppermann_hand29.tm` | the machine |
