# Roadmap

The working list of placements: done, in progress, planned, and rejected, with the reasoning. `README.md` states results; this file tracks ideas. Update it whenever a problem is added, promoted, or dropped. The assurance labels are those of `README.md` (A6): *verified* (Lean proof of the actual table), *tested*, *claimed*.

## Status board

| Problem | Π₁ form | States | Status | Next step |
|---|---|---:|---|---|
| Legendre | prime in $(n^2,(n+1)^2)$ | 29 | verified | **26 tested** (`legendre_next26.tm`): three half-read identifications; port the Legendre29 proof (rename + new boot certificate) |
| Oppermann | prime in $(n^2-n,n^2)$ and $(n^2,n^2+n)$ | 29 | verified | **28 tested** (`oppermann_next28.tm`): `g1`→`g9`; a 27-state design exists but no boot within 6000 steps |
| No odd perfect number | $\sigma(n)\neq 2n$ for odd $n$ | 29 | verified | run `tools/deadrows.py` on it |
| Lemoine | odd $n>5$ is $p+2q$ | 31 | verified | **29 tested** (`lemoine_next29.tm`): PR exit removed, NEXT by inverse failure action; both 28-state merges have no boot |
| Weak Collatz | no $3x+1$ cycle but $1,4,2$ | 43 | verified | — |
| Brocard | $n!+1=m^2$ only for $n\le 7$ | 51 | verified | — |
| Markov uniqueness | one triple per maximum | 65 | verified | — |
| Giuga | no composite $n$ with $\sum_{i=1}^{n-1} i^{n-1}\equiv -1 \pmod n$ | 83 | verified (hand) | **82 tested** (`giuga_next82.tm`): `g1`→`g9`; port the Giuga83 proof |
| Zaremba (bound 5) | every $d$ has a coprime $b<d$ with bounded partial quotients in either finite expansion | 76 | verified (hand) | no half-read identification left (only `ResetRSeparator`); structural ideas below |
| Lehmer totient | $\varphi(n)\mid n-1 \Rightarrow n$ prime | 129 | tested | hand-built with the odd-perfect divisor ring; promote to verified |
| Fermat (resolved baseline) | $a^n+b^n\neq c^n$, $n\ge 3$ | 167 | tested | Beal variant (below) is the open problem |
| Perfect cuboid | no integer box with all seven lengths integral | 192 | tested | actual-table proof |
| Erdős–Straus | $4/n=1/x+1/y+1/z$ | 198 | tested | actual-table proof |

## Half-read identification

A state read only on 0 and a state read only on 1, in every reachable configuration, can be one state; the freed rows serve a new blank-tape boot found by DFS. `tools/deadrows.py` reports the half-read states of any stored table from a warm run (the rare paths must be exercised too: seed them). Results on the verified tables: Legendre 29 → 26, Oppermann 29 → 28, Giuga 83 → 82 (all tested candidates, run in lockstep with the verified machine after the boot); Zaremba 76 has only `ResetRSeparator` half-read and no partner. The Lean ports are mechanical: the same lemmas on renamed indices plus a new `Boot` certificate, and for the gadget an argument that the identified rows are unread (the smallest block the gadget ever tests is 3 for Legendre/Oppermann and 2 for Giuga).

Structural ideas still open for Zaremba: avoid the ~13-state copy by working destructively on the input and reconstructing $(d,b)$; encode the L/R kernel role on the tape so one kernel serves both directions; merge the Fail/Success cleanup chains with a tape bit; drop the three Boot states by entering an existing chain on the blank tape. Two agents attempting these ran out of context or hit API errors before producing a table; the attempt is unfinished, not refuted.

## Hand-built replacements of compiled searches

| Problem | Compiler output | Hand-built | Reduction | Status |
|---|---:|---:|---:|---|
| Giuga | 187 | 83 | 55.6% | verified (`lean/BBRank/Giuga83`) |
| Zaremba | 153 | 76 | 50.3% | verified (`lean/BBRank/Zaremba76`) |

The compiler programs and tables remain in the artifact as `tme-*` placements. The Lean proofs are about the packed hand tables exactly as stored; finite transition certificates and observed runs are regression evidence, not premises.

- Giuga: [builder](problems/giuga/hand_giuga.py), [design](problems/giuga/DESIGN.md), [tests](tests/test_giuga_hand.py). Diagnostic variants halt at `n=2` in 133 transitions when primes are admitted and at `n=30` in 362,859 when the Korselt condition is omitted (30 is an ordinary Giuga number, not a counterexample). The actual table completes candidates 2–80 in 14,092,112 transitions; 2·10⁹-step nonhalting prefix checked.
- Zaremba: [builder](problems/zaremba/hand_zaremba.py), [design](problems/zaremba/DESIGN.md), [tests](tests/test_zaremba.py). Design history: 117 raw / 102 packed; shared input copying and single-zero separators, 99 / 86; shared quota allocation via two geometric markers, **87 / 76**. Caps 1–4 halt at denominators 4, 6, 6, 54 in 680, 2,338, 2,270, 2,199,042 transitions; cap 5 has a 2·10⁸-step nonhalting prefix. The 86- and 102-state designs are kept as reproducible baselines.

A timeout in any of these checks is a failed check, never a rejection verdict or evidence of nonhalting.

## Design notes

### Zaremba, bound 5

The statement allows either finite expansion: $[\ldots,q]=[\ldots,q-1,1]$ means the final canonical quotient may be 6 while all nonfinal quotients must be at most 5. `reference.py` now checks this explicitly, as well as coprimality; tests independently enumerate continuants through denominator 160. The former reference checked only the canonical expansion and did not match the compiler's intended convention. This mismatch is corrected rather than treated as historical verification evidence.

The 76-state table preserves input blocks `(a,b)=(d-b,b)` and copies them with one travelling-hole loop into a shrinking workspace. The quota's first cell is temporarily zero during copying and is restored before arithmetic. Mirrored subtraction kernels use a remaining block and the moving hole to switch division direction without a register swap. A nonempty quota limits strict subtractions; equality is accepted exactly when the surviving gcd block is one cell. Failure changes `(a,b)` to `(a-1,b+1)` and halts when `a` is exhausted; success changes the input to `(d,1)`. The search tests exactly `1≤b<d`. Both directions now reuse the initial quota allocation chain. One temporary work-cell marker remembers the next direction; filling the input/quota separator distinguishes reset from fresh copying. The old quota is cleared before allocation, preserving its zero-only entry contract. Tests cover 24,192 direct reset configurations, including a temporarily absent singleton right block.

**Lean verification complete:** `lean/BBRank/Zaremba76/` proves `halts_iff_not_zarembaCF` for the stored 76-state table. `Kernel` handles both mirrored sweeps for arbitrary block lengths, gaps and contexts; `Reset` the shared allocation with both markers; `Cleanup` all three exit routes, the next-candidate/next-denominator layouts and the two-step halt; `Pair` the single-pair decision by strong induction on $x+y$ against the recursion `phaseOk`, plus `ok_iff_euclidOk`; `ContinuedFraction` the equivalence with $\gcd(d,b)=1$ and a bounded expansion (canonical or trailing 1); `Search`/`Halts` the enumeration with positive progress; `Boot` the 20-step initialization. The packed table is what is proved: the packing contracts of `DESIGN.md` are not assumed anywhere in Lean. Guarded in `BBRank.Verified`. Reproduce from `lean/` with `lake build BBRank.Zaremba76.Check BBRank.Verified`.

### Giuga

The 83-state hand design replaces modular exponentiation with the equivalent prime-divisor criterion. Starting at `n=2`, it divides `n` by `d=n,n-1,...,2` with a pointer ring and a unary wrap counter. A zero remainder invokes the primality core on `d`. For a prime divisor, quotient one rejects prime `n`; otherwise `q-1` must vanish modulo both `d` and `d-1`. The first condition also rules out squared prime factors; the second is essential (30 fails it). Rejection fully clears scratch and increments `n`. The 93-state direct design becomes 83 by exact duplicate removal, a blank-entry row, and eight documented disjoint-symbol overlays.

The original 187-state power-sum compiler remains available but is no longer the current paper entry. Its old transient `n=8` decode and asymptotic runtime claim are not used as evidence for this design.

**Lean verification complete:** [Giuga/Arithmetic.lean](lean/BBRank/Giuga/Arithmetic.lean) proves the full finite-field power-sum and squarefree prime-divisor equivalence without native evaluation. [Giuga83/Statement.lean](lean/BBRank/Giuga83/Statement.lean) proves `halts_iff_not_giuga` for the actual stored 83-state table. The symbolic proof covers arbitrary-length division and both modular passes, the merged rows, complete scratch cleanup, the 24-step boot, every candidate from 2, and positive-time progress. `BBRank.Verified` guards the final endpoint with only `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`; the latter is confined to finite table/boot certificates. No Giuga conjecture proof or state minimality is claimed.

Reproduce from `lean/` with `lake build BBRank.Giuga.ArithmeticCheck BBRank.Giuga83.Check BBRank.Verified`. The exact stored-table correspondence is also checked by `tests/test_giuga_lean_table.py` and the common verified-table suite.

## Planned (ordered by expected reuse)

### Prime-gadget family (Legendre 29 / Lemoine 31 as templates)

- **Andrica**: $(p_{k+1}-p_k-1)^2<4p_k$. Keep the last prime and the gap; a new prime triggers a square-versus-$4p$ comparison by odd-number subtraction. Estimate 35–40 states.
- **Goldbach at $<25$**: Leng's 25 is verified; the Lemoine layout specialised to $p+q$ is estimated at 28–30, so not worth building unless a new idea beats 25.
- **Firoozbakht** ($p_{k+1}^k<p_k^{k+1}$): needs exponentiation; compiled first.
- **Cramér with an explicit constant**, **Bertrand-type strengthenings**: variants of the Oppermann copy rate; only if a named conjecture with a clean unary form comes up.

### Divisor-ring family (OddPerfect 29 as template)

- **Lehmer hand-built**: $\varphi(n)$ by counting coprimes with the ring; expected 50–60, would promote the existing tested 129.
- **Carmichael totient**: every $n$ has $m\ne n$ with $\varphi(m)=\varphi(n)$; the bound $m\le 2\varphi(n)^2$ makes it Π₁. Two nested totients; compiled first (estimate 150+), hand later.
- **Kurepa**: $p\nmid 0!+1!+\dots+(p-1)!$ for odd primes $p$; factorials mod $p$ by ring addition, primality by the gadget.
- **Erdős–Mollin–Walsh**: no three consecutive powerful numbers; per-prime exponent check on a ring.
- **Fortune**: the least $m>1$ with $p_n\#+m$ prime is itself prime (bounded by Bertrand); primorial plus two primality tests.

### Compiled-search family (TMBuilder)

- **Beal**: Fermat 167 plus a gcd check on a hit — turns the resolved baseline into an open problem.
- **Sierpiński $5/n$**: Erdős–Straus 198 with one constant changed.
- **Erdős–Moser**, **Goormaghtigh**, **Nagell–Ljunggren**: exponential Diophantine, Fermat-style.
- **Singmaster (bound 8)**, **explicit abc** ($c<\mathrm{rad}(abc)^2$): bounded enumerations with cheap arithmetic; abc would close the escape hatch in the excluded table.
- **Feit–Thompson**: $\gcd((p^q-1)/(p-1),(q^p-1)/(q-1))=1$; the Stephens near-miss $(17,3571)$ is a rig.
- **Gilbreath**: iterated absolute differences of the primes; tape-native but the row length grows with the prime count.

### Known-halting baselines

A machine for a *false* Π₁ statement with a known counterexample exercises the halt direction on a real theorem rather than a rig: **Pólya** (counterexample $906{,}150{,}257$), **Euler's sum of powers, $k=5$**, **Mertens** (provably halts, no explicit counterexample known). None would halt within a runnable budget; they are documentation, not experiments.

## Rejected or excluded

Kept in `README.md` ("What cannot be placed"): Collatz proper, twin primes, $\mathrm{P}\ne\mathrm{NP}$, general abc, normality, CH, sums of three cubes ($\Pi_2$, signed search), Catalan–Dickson aliquot (not Π₁), Landau/Pillai/Bunyakovsky ($\Pi_2$). **Sierpiński number $78557$** is Σ₁ in its interesting direction (the five remaining $k$ each yield a prime), so its machine halts iff the conjecture is *true*; a footnote case, not a placement.

## Tooling notes

- TMBuilder semantics that bit us: a `decnz` in car position skips its cdr on failure, so a countdown that may reach zero must be the *guard* of a loop (`label L [c.decnz, body]`), never a bare step in a `pairs` sequence; both Zaremba and Giuga had an off-by-one from this. The `x mod m` idiom (m counts itself into `s`, inline underflow detection, `x += s; m += s; x -= 1`) is now used in three programs and should move into `bb.tme`.
- `tools/boot_search.py` could try merges and boots jointly (search all merge subsets that leave a bootable free row) instead of the current two-phase use.
- A generic "seeded run → Lean `Outer` skeleton" generator would cut the port time of the prime-gadget family; the `Pointer`/`Trial`/`Prime` files are already copy-and-rename.
- Sub-agent Lean work hits context limits on the top-level composition; splitting a proof into Kernel / Reset+Cleanup / Pair+Search+Halts with explicit lemma interfaces (as done for Zaremba76) worked, one agent per slice.
- Paper: a "families" paragraph (prime gadget, divisor ring, compiled) once a third member of each exists.
