# Roadmap

The working list of placements: done, in progress, planned, and rejected, with the reasoning. `README.md` states results; this file tracks ideas. Update it whenever a problem is added, promoted, or dropped. The assurance labels are those of `README.md` (A6): *verified* (Lean proof of the actual table), *tested*, *claimed*.

## Next steps (plan of 2026-11-26)

The paper's weight is the nine verified machines, not the rank's theory, whose results are short; README and paper now lead with the machines and state that an open conjecture's rank is 1 or at least the floor. Work is ordered by how much each item changes what the paper can claim, not by how many rows it adds. More members of the prime-gadget family add rows but no new idea, so they wait.

1. **Release what exists.** Tag the current state and post the preprint; later results go in a v2. Decide the title (the current one sells the rank; something like "Small verified Turing machines for open conjectures" sells the result) and the venue (ITP/CPP or an experimental-mathematics journal; the theory alone will not carry a logic venue). Build a reviewer-facing artifact with the nine endpoints, their shared `Core`, and the tests; predecessors stay in git history and in a separate archive target.
2. **Kernel-checked certificates. Done 2026-11-26.** All nine endpoints now prove their finite table and boot certificates with `decide!` (`bb.tm_to_lean --kernel` for the generated tables), so their trust base is `propext`, `Classical.choice`, `Quot.sound`; `BBRank.Verified` guards that. The string-parsed tables check in the kernel in seconds; the only obstacle was the halting-row lemma in Markov65, Zaremba76 and Giuga82, which timed out on `machine` and is now decided on `rows` and transferred by `machine_rows`. Predecessors still use `native_decide` and are not worth converting. Still open here: moving the toolchain off `v4.14.0-rc2` (`decide!` becomes `decide +kernel` in later releases), only if the Mathlib churn is small.
3. **Lehmer hand-built, tested → verified.** `problems/lehmer/factor_design.py` is checked; next the tape layout, reusing Giuga's unary quotient division (and its Lean lemmas) three times per prime. A 60–80-state verified Lehmer removes one tested row and adds a fourth design family member.
4. **A headline target: a verified ceiling.** (Revised 2026-11-26: a Lean-formalized proof of RH was announced on 2026-11-20 and is not yet refereed; if it stands, an RH machine is a calibration rung like Fermat, so RH is dropped as a target, and the paper notes this in §4 and §7.) The ceiling side is the weakest part of the paper: the 372 (PA) and 393/432 (ZF) machines are unverified compiler output, as are both RH machines (744, and Shunia's claimed 120). A verified consistency search, of PA first, would make the ceiling a verified number rather than a reported one. Scope it before committing: size of a hand-designed or TMBuilder Con(PA) search, and whether the proof-checker can be proved correct in Lean against a Mathlib-level formalization of first-order provability.
5. **The other tested rows, cheaply first.** Shunia's claimed 120-state RH machine (arXiv:2609.30306, Sept 2026; table in its appendix) shows how far a TMBuilder output can still drop: a dispatcher specialized to the one program, an all-tapes strong-bisimulation minimizer, a shared loop tail, and a merge justified by a five-cell reachability window invariant (the same idea as our half-read identification, with a certificate). The specializer and minimizer are printed in its appendices. Try them on Lehmer 129, Fermat 167, cuboid 192 and Erdős–Straus 198 before any hand design: the cost is an afternoon, and a large drop changes all four rows at once. Then perfect cuboid and Erdős–Straus by hand, Giuga/Zaremba style; Fermat is a calibration case and can leave the headline once anything replaces it.
6. **Tooling that lowers the cost of 3–5.** A seeded-run → Lean `Outer` skeleton generator; joint merge + boot search in `tools/boot_search.py`; the REVIEW §5 code items (harness compares the rebuilt machine with `Placement.machine` and the declared count, repaired probes, pinned Python dependencies, closed smoke examples).

## Status board

| Problem | Π₁ form | States | Status | Next step |
|---|---|---:|---|---|
| Legendre | prime in $(n^2,(n+1)^2)$ | 26 | verified | only `g0/0` unread; a 25 needs a structural change |
| Oppermann | prime in $(n^2-n,n^2)$ and $(n^2,n^2+n)$ | 28 | verified | a 27-state design exists (`--turn-via-g2`) but no blank-tape boot within 6000 steps |
| No odd perfect number | $\sigma(n)\neq 2n$ for odd $n$ | 29 | verified | no half-read pair (`tools/deadrows.py`); needs a redesign to shrink |
| No odd multiperfect number | $n\nmid\sigma(n)$ for odd $n>1$ | 31 | verified | wrap-around budget on the odd-perfect ring |
| No quasiperfect number | $\sigma(n)\neq 2n+1$ (all quasiperfect numbers are odd) | 30 | verified | the proof states the odd case; formalizing Cattaneo's parity argument would state the full conjecture (Mathlib lacks divisor-count parity) |
| No odd almost-perfect number > 1 | $\sigma(n)\neq 2n-1$ for odd $n>1$ | 30 | verified | the even case (non-powers of 2) is a separate, uncovered search |
| Lemoine | odd $n>5$ is $p+2q$ | 29 | verified | both 28-state merges have no free row and no boot join within 20000 steps |
| Goldbach's other conjecture, two exceptions | every odd $n\ge3$ except 5777, 5993 is $p+2a^2$ | 42 | verified | halts on the third exception; a run to 5777 needs about $10^{13}$ steps, so the real exceptions are covered by the proof, not by simulation |
| Weak Collatz | no $3x+1$ cycle but $1,4,2$ | 43 | verified | — |
| Brocard | $n!+1=m^2$ only for $n\le 7$ | 51 | verified | — |
| Markov uniqueness | one triple per maximum | 65 | verified | — |
| Giuga | no composite $n$ with $\sum_{i=1}^{n-1} i^{n-1}\equiv -1 \pmod n$ | 82 | verified (hand) | no half-read pair left; structural ideas below |
| Zaremba (bound 5) | every $d$ has a coprime $b<d$ with bounded partial quotients in either finite expansion | 76 | verified (hand) | no half-read identification left (only `ResetRSeparator`); structural ideas below |
| Lehmer totient | $\varphi(n)\mid n-1 \Rightarrow n$ prime | 129 | tested | hand-built design via trial factorization (`problems/lehmer/factor_design.py`, checked); tape layout next |
| Fermat (resolved baseline) | $a^n+b^n\neq c^n$, $n\ge 3$ | 167 | tested | Beal variant (below) is the open problem |
| Perfect cuboid | no integer box with all seven lengths integral | 192 | tested | actual-table proof |
| Erdős–Straus | $4/n=1/x+1/y+1/z$ | 198 | tested | actual-table proof |

## Half-read identification

A state read only on 0 and a state read only on 1, in every reachable configuration, can be one state; the freed rows serve a new blank-tape boot found by DFS. `tools/deadrows.py` reports the half-read states of any stored table from a warm run (the rare paths must be exercised too: seed them). Results on the verified tables: Legendre 29 → 26, Oppermann 29 → 28, Giuga 83 → 82, all now verified (`lean/BBRank/Legendre26`, `Oppermann28`, `Giuga82`: the predecessors' developments on renamed indices, the small-$n$ cases of `prime_run`/`composite_run` restricted to the blocks the core still tests, new boot certificates); Zaremba 76 has only `ResetRSeparator` half-read and no partner. Lemoine 29 (`lean/BBRank/Lemoine29`) is a redesign rather than an identification: exit into `g0`, inverse-failure update proved by induction on $q$.

The remaining verified machines give nothing this way. Odd perfect 29 and weak Collatz 43 have no half-read pair at all. Brocard 51 and Markov 65 *appear* to have pairs in sampled runs, but the states involved (`ROUND_QSEP/1 → SEEK_HIT`, `PASS_GROW_BACK/1 → ROUND`; Brocard's `EX*`/`C*` chain) are the rare hit paths, exercised only by Markov triples and by $n = 4, 5, 7$, so the rows are live and the sampled report is a false positive. The method is sound only where the design guarantees a row is unread, as with the primality core's tests of the blocks 1 and 2.

Structural ideas still open for Zaremba: avoid the ~13-state copy by working destructively on the input and reconstructing $(d,b)$; encode the L/R kernel role on the tape so one kernel serves both directions; merge the Fail/Success cleanup chains with a tape bit; drop the three Boot states by entering an existing chain on the blank tape. Two agents attempting these ran out of context or hit API errors before producing a table; the attempt is unfinished, not refuted.

## Hand-built replacements of compiled searches

| Problem | Compiler output | Hand-built | Reduction | Status |
|---|---:|---:|---:|---|
| Giuga | 187 | 82 | 56.1% | verified (`lean/BBRank/Giuga82`, via the 83) |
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

- **Capacity offsets (done 2026-11-27).** The odd-perfect ring halts when the proper-divisor sum equals capacity minus one, so moving the capacity marker by c cells tests $s(n)=n+c$ with the unchanged steady-state rows: c = +1 is quasiperfect, c = -1 odd almost-perfect, both 30 states (one boot state; no 29-state boot exists, since only g2/0 is free once c is shifted). Search scripts and probes are in the ignored `scratch/divisor_offsets/`. Other offsets give no named open problem.

- **Lehmer hand-built**: $\varphi(n)\mid n-1$ is strictly stronger than Korselt's criterion (561 is Carmichael with $\varphi(561)=320\nmid 560$), so the Giuga-style prime-divisor machine cannot be reused as it stands. The first hand draft computed $\varphi$ by sieving a survivor block with the product formula; it reached 197 states before debugging, worse than the compiled 129, because of the primality core and the block moves between the two sides of $n$. It is kept in history (`43cc597`), not in the tree. The current design, `problems/lehmer/factor_design.py`, needs neither: a counterexample is odd and squarefree, and for squarefree $n$ the condition $\prod_{p\mid n}(p-1)\mid n-1$ holds exactly when the successive divisions $(n-1)/(p_1-1)/(p_2-1)/\dots$ are exact. Trial division by odd $d$ on a reduced cofactor $m$ finds each prime as the smallest factor of $m$ (no primality test); per prime: $m:=m/d$, reject if $d\mid m$, reject unless $(d-1)\mid X$, $X:=X/(d-1)$; halt iff at least two primes were found. It agrees with `reference.py` for $n<300$ and with an independent totient sieve for $n<200000$ (no external dependency; about 25 s); dropping the $(d-1)\mid X$ test makes it halt at 15. On tape it is the Giuga quotient division three times per prime, a ring growing by two, and one found-bit. Estimate 60–80 states.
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
