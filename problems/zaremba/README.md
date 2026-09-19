# Zaremba's conjecture

For every `d >= 2`, some `1 <= b < d` is coprime to `d` and has a finite continued fraction `b/d = [0; q1, ..., qn]` with all partial quotients at most 5. Either expansion is allowed, including one ending in 1. Equivalently, all nonfinal canonical Euclid quotients are at most 5 and the final quotient is at most 6. A counterexample is a denominator with no witness.

## Result — 2026-09-16

**Current smallest verified two-symbol placement: 76 states.** [hand_zaremba.py](hand_zaremba.py) generates [machines/zaremba_hand.tm](machines/zaremba_hand.tm) (87 raw states, 76 after structural packing). The complete blank-tape halting equivalence is `BBRank.Zaremba76.halts_iff_not_zarembaCF` in [lean/BBRank/Zaremba76/ContinuedFraction.lean](../../lean/BBRank/Zaremba76/ContinuedFraction.lean): the actual machine halts iff some `d >= 2` has no coprime `1 <= b < d` whose fraction `b/d` admits a finite continued-fraction expansion (canonical, or with a trailing 1) with all partial quotients at most 5. This verifies the encoding, not Zaremba's conjecture or minimality of the state count.

The design is Euclid's algorithm by mirrored unary subtraction: the input `1^a 0 1^b` (a = d − b) is copied to two work blocks by one travelling-hole loop; a five-cell quota bounds the strict subtractions of each phase (nonfinal quotients at most 5, the final quotient at most 6); a split with the dividend exhausted turns into the mirrored phase; both directions share one quota allocation chain, the pending direction and the reset return being recorded by two temporary tape markers. Cleanup counts the surviving work blocks, clears the quota, and moves the input separator (next `b`), merges the input (next `d`), or halts when `a` is exhausted. See [DESIGN.md](DESIGN.md) for the geometry.

The Lean development proves the packed table directly: `Copy` (the shared copy for all block lengths), `Boot` (exactly 20 steps from the blank tape to `(d, b) = (2, 1)`), `Kernel` (both sweeps, quota spending and failure, the split for arbitrary blocks, gaps and contexts), `Reset` (the shared allocation with both markers), `Cleanup` (all three exit routes and the halt), `Pair` (the single-pair decision by strong induction on `x + y` against the recursion `phaseOk`, and `ok_iff_euclidOk`), `ContinuedFraction` (`EuclidOk` equals coprimality with a bounded expansion), `Search`/`Halts` (enumeration with positive progress). The packing contracts documented in `DESIGN.md` are not assumed anywhere. Guarded in `BBRank.Verified`; axioms `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, the last only through the finite table and boot certificates.

### Finite regression evidence

`python -m pytest tests/test_zaremba.py -q` passes **95 tests** with no skips; these predate the proof and remain as regressions.

- Every pair `2 <= d <= 40`, `1 <= b < d`, for caps 1–6 on the actual packed transitions, with the raw design shadowed step by step and every forbidden read rejected.
- Both mirrored division phases for every `1 <= x,y <= 24` and each remaining quota `1..5`, checking the resulting blocks and quota, not just acceptance.
- Translated and padded work tapes; coprime and noncoprime cases; terminal quotient `cap + 1` and forbidden nonterminal `cap + 1`.
- Exact blank candidate order and exact copied blocks through the cap-4 failure at `d = 54` and through `d = 80` for cap 5.
- The shared copy loop for every `1 <= a,b <= 16` at caps 1–6, including cap 1's empty quota suffix, checking the complete output tape and restored quota marker. Counted cleanup checks cover success, gcd rejection, and quota rejection with one- and two-block workspaces, varying quotas, input blocks, and gaps of 1, 2, and 19 cells.
- Both CF expansions for all pairs through `d = 150`, independently generated bounded continuant denominators through 160, input validation, exact regeneration of all five current artifacts, and a structural packing certificate for every defined transition.
- **24,192 direct reset contracts:** both phase directions, caps 1–6, every remaining quota, work lengths 1–8, three input pairs, three gap widths, and a translated origin. Complete tape/head checks at three intermediate boundaries verify both temporary markers, including a right block of length one temporarily disappearing. A separate regression fixes the exact documented omitted-read families.
- Exact regeneration and packing certificates for the 86-state fallback and all four archived lower-cap variants; the fallback's four genuine native halts are rerun at their original transition counts. The 102-state artifact still regenerates exactly.
- Python/native agreement, the four genuine native blank-tape halts below, and a cap-5 native run with no halt in **200,000,000 transitions**. Native subprocesses have a 30-second timeout; long tests skip explicitly if the native simulator is unavailable rather than silently falling back to Python.

| Cap | States | First failing denominator | Exact blank-tape halt transitions |
|---|---:|---:|---:|
| 1 | 75 | 4 | 680 |
| 2 | 75 | 6 | 2,338 |
| 3 | 75 | 6 | 2,270 |
| 4 | 75 | 54 | 2,199,042 |
| 5 | 76 | None observed | No halt within 200,000,000 |

The state reduction trades a few additional transitions for shared control: the previous lower-cap counts were 668, 2,306, 2,240, and 2,196,020. From `lean/`, check the proof and the shared axiom guard:

```sh
lake build BBRank.Zaremba76.Check
lake build BBRank.Verified
```

## Reproduce

```sh
python problems/zaremba/hand_zaremba.py
python problems/zaremba/hand_zaremba.py --cap 1
python problems/zaremba/hand_zaremba.py --cap 2
python problems/zaremba/hand_zaremba.py --cap 3
python problems/zaremba/hand_zaremba.py --cap 4
python problems/zaremba/reference.py 200 5
python -m pytest tests/test_zaremba.py -q
```

The immediate fallback is independently reproducible with `python problems/zaremba/hand_zaremba86.py` and `--cap 1` through `--cap 4`; its CLI defaults to archived `zaremba_hand86*.tm` destinations and cannot replace current artifacts without an explicit `--output`. [DESIGN86.md](DESIGN86.md) preserves its pre-reduction contracts.

The builder reports the actual emitted count. `--raw --output <path>` emits the uncompressed design instead; `--raw` requires an explicit destination so it cannot accidentally replace the default packed artifact. The production artifact uses cap 5; the lower-cap artifacts are falsified variants, not placements for the original conjecture.

| File | Role |
|---|---|
| `reference.py` | Validated Euclid and explicit two-expansion reference predicates; witnesses and bounded failures |
| `hand_zaremba.py` | Current shared-allocation construction, blank initialization, exact table emission, and lower-cap rigs |
| `packing.py` | Deterministic structural state packing and transition-renaming certificate checker |
| `DESIGN.md` | Arithmetic and enumeration invariants; complete restrictions on omitted read branches |
| `machines/zaremba_hand.tm` | Current 76-state, cap-5 artifact |
| `machines/zaremba_hand_cap1.tm` … `machines/zaremba_hand_cap4.tm` | Exact generated halting variants |
| `../../tests/test_zaremba.py` | Finite regression tests, including bounded native tests |
| `hand_zaremba86.py`, `machines/zaremba_hand86*.tm`, `DESIGN86.md` | Archived 86-state fallback, four original halting variants, and original design contracts |
| `hand_zaremba102.py`, `machines/zaremba_hand102.tm` | Archived 102-state baseline; exact regeneration remains tested |
| `zaremba_tme.py`, `machines/zaremba_tme.tm` | Original compiler and 153-state artifact, preserved unchanged |

## Measured reduction attempts

| Construction | Raw cap-5 states | Packed cap-5 states | Disposition |
|---|---:|---:|---|
| Preserved baseline | 99 | 86 | Original 73 tests pass; archived before changes |
| Shared left/right reset, separate initial allocation | 92 | 79 | 62 finite non-artifact/non-native checks pass; superseded |
| Erase quota before checking for exhaustion | 90 | 80 | Count-only experiment; discarded because packed count increased |
| Shared initial/reset chain overwriting existing quota | 87 | 80 | 62 finite checks pass; both-read allocation loses packing opportunities |
| Clear old quota, then reuse zero-only initial allocation | 87 | 76 | Promoted after arithmetic, marker, genuine halt, and native checks |

`packing.py` was not modified. The successful reduction changes actual tape geometry/control rather than selecting new don't-care branches from observed runs. Further compression is not claimed. Formal inductiveness of the read domains, arithmetic termination, and unbounded search/halting equivalence remain the proof gaps.

## Original compiler

The 153-state TMBuilder placement is retained as prior work. Its earlier metadata reports caps 1–3 halting at `4, 6, 6`, a cap-4 halt at `54` after approximately `1.45e11` transitions, and a cap-5 nonhalt budget of `6e10`. Those compiler results were not revalidated after the hand machines superseded it, and the hand implementation does not rely on their correctness. The previous reference incorrectly tested only canonical expansions; it has now been corrected and independently tested.
