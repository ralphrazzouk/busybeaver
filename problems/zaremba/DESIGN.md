# Hand Zaremba machine: design and read-domain contracts

## Scope and counts

`hand_zaremba.py` constructs a binary, single-tape transition table with a genuine blank-tape bootstrap. The direct cap-5 design has 87 nonhalting states. `packing.py` reduces it to 76 states by identifying compatible states under the read restrictions below. The generated file has 76 rows and one halting transition, `NextCheck` reading 0. All writes and reads are binary and every transition moves left or right. There is no interpreter, external input, or arithmetic oracle in the artifact.

This is the design rationale for the packed table: 10 states fewer than the preserved 86-state design, 26 fewer than the 102-state hand design, and 77 fewer than the original 153-state compiler artifact. Both phase directions now share the initial quota allocation chain, using two temporary geometric markers instead of separate reset control. Copying, quota spending, candidate enumeration, and cleanup retain the previous algorithms. `hand_zaremba86.py`, `machines/zaremba_hand86*.tm`, and `DESIGN86.md` preserve the immediately preceding construction. These contracts and the argument below are the design rationale; tests check finite instances. The unbounded halting equivalence of the packed table is proved in `lean/BBRank/Zaremba76/` (`halts_iff_not_zarembaCF`), directly on the 76-state table, so the read-domain contracts below are documentation of why the packing was expected to work, not premises of the proof.

## Candidate layout and enumeration

At `InitBackA` reading 0, the head is immediately left of the first input block and the complete nonblank layout is:

```text
1^a 0 1^b 0 0 1^(C-1)
```

Here `a = d - b >= 1`, `b >= 1`, and `C` is the cap. The input starts at cell 0. The bootstrap writes `101` and reserves `C` quota cells, leaving the first one temporarily zero. Thus the first pair is `(d,b) = (2,1)`, and the quota suffix is empty when `C = 1`.

The shared travelling-hole copy loop preserves the input and produces, after restoring the first quota cell:

```text
1^a 0 1^b 0 1^C 0 1^a 0 1^b
```

### Why one copy loop suffices

During copying the layout is `1^a 0 1^b 0 0 1^(C-1) 0 1^x 0 1^y`, where the relevant destination grows from empty. From a hole in `a` to the end of `x`, the outward scan crosses exactly four zero separators: the `a/b` separator, the `b/quota` separator, the marked first quota cell, and the `quota/x` separator. From a hole in `b` to the end of `y`, it also crosses four: the `b/quota` separator, the marked first quota cell, the `quota/x` separator, and the `x/y` separator. The reverse scan crosses the same four in reverse before reaching the source prefix and its hole. Consecutive zeros count separately, so this also works at `C = 1` with an empty quota suffix.

`Copy` erases the current source cell. `CopyF0` through `CopyF3` cross those four separators, `CopyAppend` appends one destination cell, `CopyB0` through `CopyB3` cross four separators back, and `CopyHole` fills the hole and advances. When `Copy` reaches a source separator, `CopyEnd` examines the following cell: a 1 is the first `b` cell, which it marks and copies through the same loop; a 0 is the marked quota cell after the last `b`, which it restores to 1. `CopyDoneQ` then crosses the completed quota and enters arithmetic at `Lmark`. There are exactly two positive source blocks; `CopyEnd` never treats a quota cell as another source unit.

The copy routine is required to start with this precise single-zero layout; unlike the arithmetic workspace, its separator widths are not arbitrary. The exhaustive copy tests check all `1 <= a,b <= 16`, caps 1–6, and the complete output tape, including the restored marker. Blank enumeration tests also check the marker before copying and full quota afterward.

On rejection, cleanup removes the work and quota. `FailBackB` fills the input separator and `NextEraseA` erases the preceding cell, changing `(a,b)` to `(a-1,b+1)`. If no `a` remains, `NextCheck` halts. Otherwise the next candidate is prepared. Thus exactly `b = 1,...,d-1` is tested unless a witness occurs first; the machine does not need an extra `b = d` test.

On acceptance, cleanup again removes the work and quota. `SuccessBackB` fills the separator, `SuccessEndB` appends one cell at the right end, and `SuccessSeparate` erases the penultimate cell. This changes the input to `(a,b) = (d,1)`, increasing the denominator by one. The first block's left end never moves.

At a halt, the last rejected pair had `(a,b) = (1,d-1)`. The final separator move leaves precisely the cells `1..d` set, with the head at cell 0. The native tests check the entire tape, not just the number of ones.

## Division without restoring or swapping registers

A left phase begins with positive work blocks `1^x 0 1^y` and a quota `1^k`, `1 <= k <= C`, to the left of the work. `Lmark` marks the first right-block cell and `Lnext` walks the hole through subsequent cells; this separates first entry from end-of-sweep detection. For each divisor cell, the machine erases the leftmost cell of the left block. If the left block is still nonempty, the hole is filled and advanced. A complete traversal restores the right block and changes `x` to `x-y`; this is allowed only when `k >= 2`, after which the quota becomes `k-1`.

If erasing a dividend cell empties the left block, let `r` be the number of divisor cells consumed in this traversal. Filling the old separator makes the processed divisor prefix have length `r`; keeping the current hole produces a new separator. The result is:

```text
1^r 0 1^(y-r), where 1 <= r <= y
```

If `r < y`, this implicitly performs the first subtraction in the opposite direction: from `(r,y)` to `(r,y-r)`. The machine resets the quota to `C` and starts the mirrored right phase. If `r = y`, only one block remains, and the phase terminates. Its length is the gcd; the pair is accepted exactly when it has length one. The right kernel is the geometric mirror, producing `(x-r,r)` or terminating with one block.

For a complete phase, the number of full traversals before the split is `floor((dividend-1)/divisor)` and the residual is `(dividend-1) % divisor + 1`. The local arithmetic tests check this formula for both kernels and all small blocks and quotas, including rejection when that number is at least the available quota.

### Why the cap is correct

Every phase has already accounted for one strict subtraction. Initially this is the known subtraction `(d,b) -> (d-b,b)`; after a split it is the subtraction implicitly performed by retaining the hole as the separator. The quota starts at `C`, representing `C-1` further full traversals plus one sentinel cell. A quotient that switches sides requires its full number of strict subtractions, so a nonfinal canonical quotient is at most `C`. At equality, the last subtraction to zero is not a strict subtraction and is not charged; the final canonical quotient may therefore be `C+1`. Equality at a block longer than one is rejected regardless of the quotient count.

This is exactly the two-expansion convention: the last canonical quotient `q >= 2` can be replaced by `q-1,1`. In particular, `(d,b,C) = (6,1,5)` succeeds, `(7,1,5)` fails, and `(13,2,5)` fails because its quotient 6 is nonfinal. Common factors still cause rejection.

All phases strictly reduce the sum of the work blocks until rejection or equality. A quota operation and each scan cover a finite block or a bounded gap. Thus the informal invariants give finite termination of each candidate test, not just bounded observed runtime.

## Quota and cleanup boundaries

The quota's left boundary is fixed during a candidate. After copying has restored its marked first cell, spending quota erases only its rightmost cell and never erases its final sentinel. Reset temporarily erases the entire quota, then restores exactly `C` ones starting at its original left boundary, so it cannot overlap the work: the initial one-cell gap is preserved or enlarged as arithmetic shrinks the work interval. Nonemptiness is an invariant at division/cleanup boundaries, not during the interior of a reset.

### One allocation chain, two geometric return markers

A nonterminal left split leaves `1^x 0 1^y`, with `x,y >= 1`, and the head on the first right-block cell. `Lsplit` erases that cell before walking left through `ResetRSeparator` and `ResetWalkX`. The temporary work layout is `1^x 00 1^(y-1)`. The additional zero remembers that the next phase must be rightward. A nonterminal right split instead leaves the first right cell untouched, retaining `1^x 0 1^y`, and enters the same `ResetWalkX` path. The marker works even when `y = 1`: the right block is then temporarily absent, but no reset state searches for it.

`ResetFindQ` skips the quota/work gap and erases the last quota cell. `ResetBackQ` erases the remaining quota while moving left, stopping at the single input/quota separator. It fills that separator with 1 and turns right into `InitQ0`. This second marker records a reset return rather than a fresh-copy return. Crucially, the entire quota reservation is now blank, so the original **zero-only** allocation chain remains valid: `InitQ0` leaves the first quota cell zero, and the remaining `C-1` states write the quota suffix. No new omitted reads are justified by sampling.

`InitTurn` and `InitBackQ` return across the suffix to the marked first quota cell. `InitBackMarked` now reads the cell immediately to its left. On 0, it follows the original fresh-candidate path through the input to `Copy`. On 1, it restores the input/quota separator to 0 and steps right into `CopyEnd`, which sees the marked first quota cell 0, restores it to 1, and enters `CopyDoneQ`. This returns across the quota and the possibly enlarged work gap through `ReturnL` and `EnterL`. Both markers use cells whose positions are fixed by the local layout, not an absolute tape origin.

`EnterL` crosses the positive left work block and its first separator cell, arriving at `Lmark` on the first right-block cell. Reading 1 marks that cell and starts an ordinary left phase. Reading 0 identifies the pending right phase, restores the erased right cell to 1, and steps left into `EnterR` on the retained separator; `EnterR` turns left to `Rmark` at the last left-block cell. Thus both quota and original work pair are exactly restored, with the next phase selected geometrically. Only `Lnext`, not `Lmark`, treats a zero as the end of a left sweep.

The reset contract tests cover both directions, caps 1–6, every remaining quota `1..C`, positive work lengths `x,y = 1..8`, three input pairs, gaps 1, 2, and 19, and a translated origin: 24,192 reset configurations. They check the complete tape/head at entry to `InitQ0`, at `InitBackMarked`, and at the next phase's `mark`, including the erased-quota interval, the filled source separator, and the temporarily missing singleton right block.

Cleanup does not infer a boundary from two consecutive zeros. A quota rejection occurs only after a complete traversal with two positive work blocks, so `FailAcrossX` and `FailAcrossY` cross exactly two blocks and `FailEraseY` erases the right block before `FailErase` erases the left. At equality exactly one work block remains; the gcd rejection path enters `FailErase` directly, while acceptance enters `SuccessErase`. Either route then skips any number of zeros to the quota, clears it, and crosses the single input/quota separator to reach the preserved `b` block.

This distinction allows both initial gaps to be single zeros without confusing a nonempty quota with a work block. It still handles arbitrary enlargement of the quota/work gap during arithmetic. The cleanup tests exercise all three routes, quota lengths 1, 3, and 5 where permitted, input blocks of lengths 1–6, and gaps of 1, 2, and 19. Arithmetic and cleanup support translated/padded valid workspaces; the copy loop separately requires its exact separator layout.

## All omitted reads, and why they are omitted

The direct table is total, but explicitly omitted branches are filled with dummy self-loops and recorded in `unused`. Packing may replace these branches. They are **not** inferred from a coverage sample. The following is the complete family of read-domain restrictions for positive candidate blocks; the tests also reject every execution of a recorded omitted branch.

| States | Required read | Geometric justification |
|---|---:|---|
| `Boot`, `BootGap`, `BootB` | 0 | Three successive cells of the initial blank tape, before any return move |
| `InitQ0` … `InitQ(C-1)`, `InitTurn` | 0 | Quota reservation cells and the blank immediately after them. Candidate cleanup or `ResetFindQ`/`ResetBackQ` has cleared the entire reservation; shrinking work never enters it or its right gap. `InitQ0` leaves its cell zero as the copy/reset-completion marker |
| `Lerase`, `Rerase` | 1 | One step inward from the blank outside a nonempty dividend block; emptying that block diverts control through `check` and never reenters `erase` |
| `LterminalSep`, `RterminalSep` | 0 | The retained travelling hole, entered only after detecting an empty complementary block at a split |
| `LterminalOne`, `RterminalOne` | 1 | The surviving block at equality is nonempty (`r >= 1`) |
| `FullLEraseQ`, `FullREraseQ` | 1 | The last quota cell, reached by stepping back from a check of its penultimate cell; the success path requires at least two quota cells |
| `FailAtQ` | 1 | The sole remaining quota sentinel, not erased on an exhausted-budget failure |
| `ResetRSeparator` | 0 | A left split has erased the first right-block cell and stepped left into the retained hole |
| `NextEraseA` | 1 | The last cell of a positive `a` block, reached from the just-filled input separator |
| `SuccessSeparate` | 1 | The former last cell of the positive `b` block, reached immediately after appending its new last cell |

`InitBackMarked` now has both reads defined, as do `Lmark` and `Lnext`; their different meanings are specified above. A regression checks that the omitted-read set is exactly the families in this table for caps 1–6. The contracts do not apply to arbitrary states on arbitrary tapes. In particular, entering a gap state on a 1 or an erasing state on a 0 is outside the design and need not have the same behavior after packing.

## Structural packing certificate

A proposed identification recursively identifies successor states whenever both states define a transition for the same read symbol. A mismatch in write, direction, or halt/nonhalt behavior rejects the proposal. Among compatible proposals the packer greedily chooses one removing the most states, with deterministic source-order tie breaking. It never executes a machine to select a merge.

For every original defined transition `(q,s) -> (w,dir,q')`, `check_certificate` checks that the packed transition at `(alias(q),s)` is exactly `(w,dir,alias(q'))`, with halt preserved. This is a finite table identity checked for **all** defined edges, not only visited edges. Conditional on the read-domain invariants, induction gives a step-for-step simulation with identical tape and head, and state related by `alias`. Every local arithmetic test and blank enumeration test runs the packed transitions with the direct machine as a shadow, checking this relation and the read domains at every step.

The cap-5 result identifies the following pairs; all other states retain separate representatives:

```text
Boot              LterminalOne
BootGap           Ledge
BootB             Lerase
PrepareB          RterminalSep
InitQ0            RterminalOne
InitQ1            Rerase
InitQ2            FullLEraseQ
InitQ3            FullREraseQ
InitQ4            FailAtQ
InitTurn          NextEraseA
LterminalSep      SuccessSeparate
```

The unchecked part of the packing certificate alone would be the unbounded inductiveness of the geometric contracts; the Lean development removes that gap by proving the packed table directly. The native tests additionally execute the emitted tables without shadow control, reproduce every lower-cap blank halt, compare complete configurations with the independent Python simulator, and run cap 5 for 200 million transitions without a halt. None of these finite checks is presented as a formal proof.
