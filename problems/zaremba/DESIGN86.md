# Archived 86-state Zaremba machine: design and read-domain contracts

This is the pre-reduction design record. References below to `hand_zaremba.py` and `machines/zaremba_hand.tm` describe the archived `hand_zaremba86.py` and `machines/zaremba_hand86.tm`, not the current builder/artifact. The archived CLI defaults to the `zaremba_hand86*.tm` filenames, so reproducing this fallback does not replace the current placement.

## Scope and counts

`hand_zaremba.py` constructs a binary, single-tape transition table with a genuine blank-tape bootstrap. The direct cap-5 design has 99 nonhalting states. `packing.py` reduces it to 86 states by identifying compatible states under the read restrictions below. The generated file has 86 rows and one halting transition, `NextCheck` reading 0. All writes and reads are binary and every transition moves left or right. There is no interpreter, external input, or arithmetic oracle in the artifact.

This is 16 states smaller than the archived 102-state hand design. The requested 76-state target remains unmet by 10 states. The changes are confined to copying and layout/cleanup: single-zero separators replace the double gaps, and one copy loop serves both input blocks. The arithmetic kernels and separate quota allocation/reset chains remain. These contracts and the argument below are informal; tests check finite instances. Neither the contracts nor the unbounded halting equivalence have been formally proved.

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

A left phase begins with positive work blocks `1^x 0 1^y` and a quota `1^k`, `1 <= k <= C`, to the left of the work. `Lmark` walks a hole through the right block. For each divisor cell, the machine erases the leftmost cell of the left block. If the left block is still nonempty, the hole is filled and advanced. A complete traversal restores the right block and changes `x` to `x-y`; this is allowed only when `k >= 2`, after which the quota becomes `k-1`.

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

The quota's left boundary is fixed during a candidate. After copying has restored its marked first cell, spending quota erases only its rightmost cell and never erases its final sentinel. Resetting it writes exactly `C` ones starting at its original left boundary, so it cannot overlap the work: the initial one-cell gap is preserved or enlarged as arithmetic shrinks the work interval.

Cleanup does not infer a boundary from two consecutive zeros. A quota rejection occurs only after a complete traversal with two positive work blocks, so `FailAcrossX` and `FailAcrossY` cross exactly two blocks and `FailEraseY` erases the right block before `FailErase` erases the left. At equality exactly one work block remains; the gcd rejection path enters `FailErase` directly, while acceptance enters `SuccessErase`. Either route then skips any number of zeros to the quota, clears it, and crosses the single input/quota separator to reach the preserved `b` block.

This distinction allows both initial gaps to be single zeros without confusing a nonempty quota with a work block. It still handles arbitrary enlargement of the quota/work gap during arithmetic. The cleanup tests exercise all three routes, quota lengths 1, 3, and 5 where permitted, input blocks of lengths 1–6, and gaps of 1, 2, and 19. Arithmetic and cleanup support translated/padded valid workspaces; the copy loop separately requires its exact separator layout.

## All omitted reads, and why they are omitted

The direct table is total, but explicitly omitted branches are filled with dummy self-loops and recorded in `unused`. Packing may replace these branches. They are **not** inferred from a coverage sample. The following is the complete family of read-domain restrictions for positive candidate blocks; the tests also reject every execution of a recorded omitted branch.

| States | Required read | Geometric justification |
|---|---:|---|
| `Boot`, `BootGap`, `BootB` | 0 | Three successive cells of the initial blank tape, before any return move |
| `InitQ0` … `InitQ(C-1)`, `InitTurn` | 0 | Fresh quota reservation cells and the blank immediately after them; previous work and quota were completely cleared. `InitQ0` leaves its cell zero as the copy-completion marker |
| `InitBackMarked` | 0 | The single input/quota separator, reached after `InitBackQ` stops at the marked first quota cell; this remains true when the quota suffix is empty at cap 1 |
| `Lerase`, `Rerase` | 1 | One step inward from the blank outside a nonempty dividend block; emptying that block diverts control through `check` and never reenters `erase` |
| `LterminalSep`, `RterminalSep` | 0 | The retained travelling hole, entered only after detecting an empty complementary block at a split |
| `LterminalOne`, `RterminalOne` | 1 | The surviving block at equality is nonempty (`r >= 1`) |
| `FullLEraseQ`, `FullREraseQ` | 1 | The last quota cell, reached by stepping back from a check of its penultimate cell; the success path requires at least two quota cells |
| `FailAtQ` | 1 | The sole remaining quota sentinel, not erased on an exhausted-budget failure |
| `ResetRSeparator` | 0 | A left split has stepped into the nonempty right block and then returned one cell to its retained hole |

| `NextEraseA` | 1 | The last cell of a positive `a` block, reached from the just-filled input separator |
| `SuccessSeparate` | 1 | The former last cell of the positive `b` block, reached immediately after appending its new last cell |

The contracts do not apply to arbitrary states on arbitrary tapes. In particular, entering a gap state on a 1 or an erasing state on a 0 is outside the design and need not have the same behavior after packing.

## Structural packing certificate

A proposed identification recursively identifies successor states whenever both states define a transition for the same read symbol. A mismatch in write, direction, or halt/nonhalt behavior rejects the proposal. Among compatible proposals the packer greedily chooses one removing the most states, with deterministic source-order tie breaking. It never executes a machine to select a merge.

For every original defined transition `(q,s) -> (w,dir,q')`, `check_certificate` checks that the packed transition at `(alias(q),s)` is exactly `(w,dir,alias(q'))`, with halt preserved. This is a finite table identity checked for **all** defined edges, not only visited edges. Conditional on the read-domain invariants, induction gives a step-for-step simulation with identical tape and head, and state related by `alias`. Every local arithmetic test and blank enumeration test runs the packed transitions with the direct machine as a shadow, checking this relation and the read domains at every step.

The cap-5 result identifies the following pairs; all other states retain separate representatives:

```text
Boot              Rerase
BootGap           Ledge
BootB             Lerase
PrepareB          RterminalSep
InitQ0            RterminalOne
InitQ1            FullLEraseQ
InitQ2            FullREraseQ
InitQ3            FailAtQ
InitQ4            NextEraseA
InitTurn          Lsplit
InitBackQ         LterminalSep
InitBackMarked    LterminalOne
ResetRSeparator   SuccessSeparate
```

The unchecked part is the unbounded inductiveness of the geometric contracts, not the finite transition-renaming identity. The native tests additionally execute the emitted tables without shadow control, reproduce every lower-cap blank halt, compare complete configurations with the independent Python simulator, and run cap 5 for 200 million transitions without a halt. None of these finite checks is presented as a formal proof.
