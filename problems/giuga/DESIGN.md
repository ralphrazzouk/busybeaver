# Giuga hand machine: 83 states, two symbols

Status: **verified** for the full conventional power-sum Giuga conjecture, not just the ordinary Giuga-number condition or an abstract search algorithm. The endpoint is `BBRank.Giuga83.halts_iff_not_giuga` in [Statement.lean](../../lean/BBRank/Giuga83/Statement.lean); `nonhalts_iff_giuga` gives the equivalent nonhalting formulation. The stored 83-state table is unchanged. This document explains the construction, the completed Lean proof, and separately labeled historical finite evidence.

## Arithmetic specification

For `n >= 2`, let `S(n) = sum(a^(n-1), a=1..n-1)`. The target is a **composite** `n` with `S(n) == -1 (mod n)`.

The equivalent divisor criterion is squarefree `n` such that, for every prime `p | n`, both `p | (n/p - 1)` and `(p-1) | (n-1)` hold. Because `n == n/p (mod p-1)` when `p | n`, the second test can instead use `(p-1) | (n/p - 1)`.

Why squarefreeness is not a missing machine test: if `p^2 | n`, then `n/p - 1 == -1 (mod p)`, so the first test fails. More generally, reduce the power sum modulo a prime divisor `p`. Its residue is `-(n/p)` when `(p-1) | (n-1)`, and zero otherwise, by the sum of powers over the finite field. A residue of `-1` therefore forces both conditions, including squarefreeness. Conversely those conditions give residue `-1` modulo every prime factor, and squarefreeness lets the Chinese remainder theorem give residue `-1` modulo `n`. [Arithmetic.lean](../../lean/BBRank/Giuga/Arithmetic.lean) formalizes the arithmetic equivalence, and the separate [Giuga83](../../lean/BBRank/Giuga83/README.md) development proves the actual table's implementation. `Statement.lean` composes them into the full power-sum halting equivalence. Lean's `PowerSum` sums over `range n`; for `n >= 2`, its extra zero term vanishes, so this is the conventional sum above.

**30 is not a counterexample.** It is squarefree and satisfies the ordinary Giuga conditions at `2,3,5`, but at `p=5`, `n/p-1=5` is not divisible by `4`. Its actual power-sum residue is `15`, not `29`. Carmichael/Korselt alone is insufficient too; the reference tests include `561`, `1105`, and `1729`.

The machine's algorithm is:

```text
for n = 2, 3, 4, ...:
    for d = n, n-1, ..., 2:
        divide n by d
        if the remainder is nonzero: continue
        if d is composite: continue
        q = n/d
        if q == 1: reject n                   # exactly the prime n=d case
        x = q-1
        if x mod d != 0: reject n             # Giuga and squarefreeness
        if x mod (d-1) != 0: reject n         # Korselt, NOT optional
    halt                                     # d=1 endpoint
```

Starting at `d=n` makes the same primality gadget exclude prime candidates without a separate compositeness flag. After a successful prime-divisor stage the ring has already shrunk to `d-1`; that divisor is still tested, not skipped. Every rejection increments `n` by exactly one, including even candidates.

## Tape and local contracts

Tape symbols are `0,1`; all unspecified cells are zero. `L,R` each move one cell. In the stored NQL table and its simulators, a `HALT` target executes its write and move before halting. The emitted file's first state is `g0`, entered at cell zero on the entirely blank tape. Lean instead uses `Core.Multi` on an infinite tape: the stored `0 R HALT` row is represented by `none`, preserving the halting event without retaining a post-halt configuration. The proof does not assert the simulator's final write/move endpoint.

Let the source block start at cell `s`. A clean arithmetic tape is:

```text
1^q 0 1^n 0 C(d,j) 0 [phase marker]
      ^ s     ^ s+n+1
```

More precisely, `N` occupies `[s,s+n)`, `Q` occupies `[s-q-1,s-1)`, and the ring occupies `[s+n+1,s+n+1+d)`. The ring has exactly one zero, at offset `j`; all its other cells are ones. The optional second-pass marker is a one at `s+n+d+2`, with a zero separating it from the ring. Empty `Q` is permitted. Contract tests compare the **entire set of one-cells**, not just decoded lengths, and include translated configurations.

Names below are logical labels in the 93-state source table. Some share physical states in the 83-state output; the symbol preconditions distinguish them. `DIV` and `MOD` also occur during travelling-hole passes, so their state name alone does not identify a clean entry.

| Operation | Entry | Exit and contract |
|---|---|---|
| Initialization | `COPY` on the first cell of an isolated `1^n`, `n>=1` | Clean `DIV` on that same cell, `Q=0`, ring `(n,0)`; source restored |
| Division | Clean `DIV` on source start, `n>=1`, `d>=1`, `Q=0`, ring `(d,0)` | `DIV_RESULT` on the ring's first cell; `Q=ceil(n/d)`, pointer `(-n) mod d`, source intact |
| Primality | `g0/1` on first cell of `1^d`, left and right separators zero | `PRIME_LEFT` on the last cell iff prime, otherwise `SHRINK_END` inside the block; tape unchanged |
| Single modular pass | `MOD` on first `Q` cell, or its right separator if `Q=0`; `n>=1`, `d>=1`, ring `(d,0)` | `MOD_RESULT` on ring start, pointer `(-Q) mod d`; source, `Q`, and optional phase marker unchanged |
| Prime-divisor stage | `PRIME_LEFT` on last cell of full `1^d`, `d>=2`, `Q=q>=1` | Reject iff `q=1` or either modular condition fails; otherwise clean `DIV` with ring `(d-1,0)` and `Q=0` |
| Nondivisor skip | `DIV_RESULT` with nonzero pointer, `d>=2` | Clean `DIV`, same source, ring `(d-1,0)`, `Q=0` |
| Rejection cleanup | `REJECT_D` on ring start; any pointer and either marker value | `NEW_N/0` on `s-1`, with only the original source left; the ensuing write and copy enter candidate `n+1` at `s-1` |
| Acceptance | `DIV_RESULT` on a length-one zero ring, `Q=n` | Halt in two transitions; source and quotient retained, ring cell written one |

A ring decrement wraps on the *first* count because the pointer starts at zero. Thus the wrap counter is `ceil(n/d)`, not `floor(n/d)`. The machine uses that counter only when the remainder is zero, where it equals the required quotient. Tests explicitly include `d>n` and nondivisible inputs to catch this distinction.

Division and the two modular passes use separate ring-return routes, so division alone appends quotient cells. Travelling holes restore the source on every iteration. For the two modular passes, the first successful pass shrinks the ring by one and installs the phase marker; the second successful pass erases the marker and clears `Q`. Failure in either pass fills the pointer before erasing the ring, including the phase marker, so internal zeros cannot truncate cleanup.

At a simulator halt under the stored NQL convention, the head is two cells right of the single ring one. Walking left from there identifies the source and quotient blocks, which both have length `n`. The test decoder requires exactly those two blocks and the ring one, with no other one-cells. It does not decode intermediate tapes as witnesses. These are simulator endpoint checks; the formal halting equivalence uses infinite `Multi` semantics and does not claim a post-halt head position.

## State accounting and overlays

`hand_giuga.py` embeds a self-contained 93-row design, including the 18-state prime gadget adapted from the anonymous 2016 / Leng Tm25 construction also used in `tools/hand.py`. It does not load the odd-perfect tables, invoke TMBuilder, call an arithmetic oracle, or require an external seed. Its only project imports are the existing table representation and writer.

The emitted machine has **83 nonhalting states**, **166 transitions**, and exactly one halting transition, `DIV_ZERO/0`. The first state is `g0`. The unmodified predecessor has 187 states: the reduction is 104 states, about 55.6%, and meets the requested `<=93` target.

The 93-to-83 transformation removes one exact duplicate (`NEW_N` has the same rows as `BOOT1`), places the blank boot in the gadget's unused `g0/0` row, and overlays eight pairs. It is not a general quotient valid on arbitrary malformed tapes. The Lean proofs execute the actual reduced table directly and establish the required input symbols at the overlaid call sites for arbitrary legal lengths. They do not assume a raw-to-reduced simulation contract or infer safety from bounded non-reachability. Historical finite tests additionally check retained transitions under these entry contracts and run the original and reduced machines in lockstep.

| Physical state | Zero-only logical entry and reason | One-only logical entry and reason |
|---|---|---|
| `BOOT1` | `BOOT1` / `NEW_N`: the second blank boot cell or the cleared cell left of the source | `INIT_RING`: first cell of the freshly copied, nonempty ring |
| `PRIME_NSEP` | Source/ring separator | `DROP_Q`: first cell of nonempty quotient after a successful division |
| `DIV_BACK` | Source/ring separator after initialization | `D_LAST`: last cell of the filled ring during division wrap |
| `CLEAR_N` | Source/ring separator before quotient cleanup | `M_LAST`: last cell of the filled ring during modular wrap |
| `MOD_TO_N` | Source/ring separator before the second modular pass | `SHRINK_LAST`: last cell of a full ring of length at least two |
| `AFTER_MOD` | Ring's right separator after removing the phase marker | `PHASE_SHRINK`: last cell of a ring of length at least two after the first pass |
| `PHASE_MARK` | Old right separator, before installing the marker | `SHRINK_FIRST`: first cell of the remaining nonempty full ring |
| `REJ_SEP` | Ring's right separator after clearing the marker | `PRIME_ZERO`: first cell of the restored nonempty prime block |

The `g0/0` reuse is justified by the primality entry requiring a nonempty block and by the gadget's separate exits. It is not justified merely because a bounded search failed to visit that row. The same distinction applies to every overlay, with the symbol preconditions now handled in the symbolic execution proofs. The code's `ALIASES` and `ENTRY_SYMBOLS` make logical checkpoints explicit in tests.

## Formal verification

The complete endpoint in `BBRank.Giuga83.Statement` is:

```lean
theorem halts_iff_not_giuga :
    Multi.Halts M83.machine (by decide : 0 < 83) ↔ ¬ BBRank.Giuga.GiugaConjecture

theorem nonhalts_iff_giuga :
    ¬ Multi.Halts M83.machine (by decide : 0 < 83) ↔ BBRank.Giuga.GiugaConjecture
```

| Proof modules | Scope |
|---|---|
| `Giuga/Arithmetic` | Both divisor conditions, squarefreeness, finite-field power sums, and the equivalence to the conventional power-sum conjecture |
| `Giuga83/Machine83`, `Rows`, `Macros`, `Tape` | Frozen table, symbolic rows, actual infinite-tape steps, arbitrary-length scans, and blank tails |
| `Giuga83/Pointer`, `Trial`, `Prime` | Unbounded primality/compositeness gadget and restoration of its block and surrounding contexts |
| `Giuga83/Copy`, `Boot` | Source-preserving copy and exact 24-step blank boot, with no earlier DIV entry or halt |
| `Giuga83/Division`, `Modulo` | Total arithmetic, including `d>n`, ceiling wrap counts, exact quotients on divisors, and cyclic modular invariants |
| `Giuga83/Cleanup`, `Stage`, `PrimeStage` | Symbolic overlay preconditions, `q=1` rejection, both modular passes, phase marker, and complete scratch cleanup |
| `Giuga83/Divisor`, `Candidate`, `Halts` | All descending divisors, acceptance/rejection, enumeration of every candidate before the first witness, positive progress, and no hidden halt |
| `Giuga83/Statement` | Actual-table divisor-criterion theorem composed with `divisorConjecture_iff_giugaConjecture` to obtain the full power-sum statement |

The composite gadget theorem continues through the `SHRINK_END` scan to the restored block's right separator, the boundary used by the shrink theorem; it does not identify that later boundary as the first composite exit inside the block. All unbounded paths are proved by symbolic execution and induction using `Core.Multi`, `Core.Copy`, `Core.Framework`, and `Core.Determinism`, not by running candidates to a fixed step limit.

The full machine theorem uses only `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. Native decisions are restricted to finite table certificates and the 24-step boot, including its strict prefixes. The arithmetic equivalence uses only `propext`, `Classical.choice`, and `Quot.sound`; it has no native-decision dependency. There are no custom axioms, admitted contracts, or unfinished proofs in the conventional halting equivalence. `Check.lean` and `ArithmeticCheck.lean` expose the axiom audits; the exact `.tm`/Lean table correspondence is checked by `tests/test_giuga_lean_table.py`.

Build from `lean/` with pinned Lean `4.14.0-rc2`:

```sh
lake build BBRank.Giuga83.Statement BBRank.Giuga83.Check BBRank.Giuga.ArithmeticCheck
```

See the [Lean README](../../lean/BBRank/Giuga83/README.md) for the detailed proof structure and validation record.

## Historical finite validation — 2026-09-16

The following measurements predate the verification/status promotion and are retained as finite implementation evidence, not as the justification for the universal proof. They were not rerun for this documentation update.

Run from the repository root:

```sh
python problems/giuga/hand_giuga.py
python -m pytest tests/test_giuga_hand.py -q -s
python problems/giuga/reference.py 120
tools/tmrun/tmrun.exe problems/giuga/machines/giuga_hand.tm 2000000000
```

The last command is the Windows native executable already present in this checkout. No native tool is rebuilt or edited by these tests; native-specific tests skip if a current prebuilt executable is unavailable. On other systems, use the corresponding prebuilt `tmrun` executable. The two-billion-step run is an additional bounded nonhalting observation, not a witness or a proof.

Historical measurement on 2026-09-16: **248 tests passed in 19.68 seconds**, including all four native tests (no skips). The standalone `reference.py 120` check also passed. These counts and timings describe that run, not the current integration suite.

| Run | Result |
|---|---|
| Blank boot, actual 83-state table | First clean `n=2,d=2` entry at step **24**, head `0`, one-cells `{0,1,4}` |
| Complete blank search sequence | Every candidate `2..80` entered, rejected, and reset in order; after step **14,092,112** the source for `81` occupies `[-79,2)`, the head is `-80`, and the state is `COPY_LEFT` |
| Actual table, existing native simulator | **2,000,000,000** steps, no halt; head `74`. No candidate number inferred from this transient tape |
| Admit primes (`require_composite=False`) | Halt at step **133**; complete endpoint tape decodes to **n=2** |
| Omit Korselt (`korselt=False`) | Halt at step **362,859**; complete endpoint tape decodes to **n=30**, an ordinary Giuga number, **not** a counterexample |

The diagnostic variants each retain 83 rows and change only the indicated decision transitions. They are not alternative placements for the actual conjecture.

Finite contract coverage includes division for every `1<=n<=25, 1<=d<=26`; modular passes for source lengths `1,2,7,30`, every modulus `1..11`, and every input `0..24`; prime-gadget inputs `2..80` with nonblank surrounding tape; and complete candidate decisions for `2..80,97,121`. The two-condition stage is checked in both raw and reduced machines for source lengths `1,4,30`, divisors `2..11`, quotient values `1..20` and constructed successful multiples. These local stage fixtures intentionally allow independently chosen arithmetic inputs, rather than pretending that a known conjecture counterexample exists.

Cleanup tests cover every pointer in rings of lengths `1..10`, empty and nonempty quotient blocks, both phase-marker values, and source lengths `1,2,7,30`. Initialization and the accepting endpoint cover lengths `1..30`. Separate tests check nondivisor shrinking, the exact failing `p=5` Korselt pass for `30`, native/Python agreement including halting tapes, every contractual overlay row, and raw/reduced blank lockstep. Reference checks compare the divisor criterion with independently computed modular power sums for `2..500` and selected Giuga/Carmichael numbers.

The `n=121` full-candidate test exceeded its initial two-million-step fixture budget; the final test uses a ten-million-step bound and reaches the actual rejection and reset. A budget exhaustion is treated as a test failure, never as evidence of rejection or nonhalting.

## Scope and preserved predecessor

There is no remaining proof gap in the full conventional power-sum halting equivalence for the unchanged 83-state table. This verifies the search machine, not the truth or falsity of Giuga's conjecture; no real halting counterexample is known. The positive acceptance endpoint and diagnostic rigs remain useful finite path checks, but neither diagnostic variant is the verified conjecture machine. Verification concerns legal blank-tape execution and its proved local invariants, not arbitrary malformed entries or simulator post-halt configurations.

`giuga_tme.py` and `machines/giuga_tme.tm` are unchanged byte-for-byte, with baseline SHA-256 hashes pinned in the Giuga-specific tests. The old 187-state program's rigs were not rerun. Its historical transient `n=8` claim is not carried forward as measured evidence: a valid compiler register decode must account for automatically allocated registers such as `nop` and the actual decoding checkpoint. The new hand machine has no compiled register file or `nop` register.

This documentation/status update changes only the Giuga-local documentation and metadata, the hand builder's documentation, and the Giuga83 Lean README. It leaves the table, executable builder logic, predecessor files, tests, shared integration, root README, and paper untouched. Shared verification guards and integration tests are maintained separately by the integrating owner. `problem.yaml` follows the repository's `bb.repo.load_problem` format; an editor schema expecting different keys is not the metadata contract.
