# The Busy Beaver rank

For a sentence $A$ and a theory $T$, the **Busy Beaver rank** $n_T(A)$ is the least number of states of a two-symbol Turing machine $M$ such that

$$
T \vdash \text{Halts}(M) \leftrightarrow \neg A.
$$

The main result is thirteen small two-symbol Turing machines, each searching for a counterexample to an open conjecture, with Lean 4 proofs that the stored transition table halts from the blank tape exactly when the conjecture fails: **Legendre 26, Oppermann 28, odd perfect 29, odd multiperfect 31, quasiperfect 30, odd almost-perfect 30, Lemoine 29, Goldbach's other conjecture with only two exceptions 42, weak Collatz 43, Brocard 51, Markov 65, Zaremba 76, and Giuga 82**. They are designed by hand on the tape; Giuga and Zaremba began as compiler outputs of 187 and 153 states, which remain in the artifact. Four TMBuilder searches—Lehmer 129, Fermat 167, perfect cuboid 192, and Erdős–Straus 198—are tested candidates without proofs. The repository contains the paper (`paper/`), machine artifacts and metadata (`problems/`), proofs (`lean/`), and tooling (`src/bb/`, `tools/`).

**What the numbers mean.** A placement at $n$ proves $n_T(A) \le n$; no count here is claimed minimal. If $T$ proves or refutes $A$, then $n_T(A) = 1$, so the rank of an open conjecture is either 1 or (under the floor's hypothesis below) at least 6, and which of the two holds is itself open. The counts are therefore the sizes of the smallest searches we have built and proved correct, not measurements of how hard the conjectures are.

The paper sources and PDF are under `paper/`. Run `python -m bb.ladder` to generate `LADDER.md` from the placement metadata. Ideas, designs in progress, and the queue of candidate problems are tracked in `ROADMAP.md`.

**Disclosure**: most of the code here, including the register programs, the tooling, and the Lean development, was generated with Claude Opus 5, Claude Fable 5.1, and OpenAI GPT-6 Astra under the authors' direction. Every result was checked as described in the paper (Sections 5 and 6).

## The reduction

Fix the standard model: one tape, two symbols, blank initial tape, halting on an undefined transition, steps counted as bbchallenge does. $\mathrm{BB}(n)$ is the maximum number of steps a halting $n$-state machine runs. For a $\Pi_1$ sentence $A \equiv \forall x\,P(x)$ with $P$ decidable, the machine $M_A$ enumerates $x$, checks $P(x)$, and halts at the first failure:

$$
\text{Halts}(M_A) \leftrightarrow \exists x\,\neg P(x) \leftrightarrow \neg A.
$$

If $M_A$ has $n$ states and has not halted after $\mathrm{BB}(n)$ steps, it never halts, so the value $\mathrm{BB}(n)$ decides $A$.

The relativization to $T$ is essential. Without it every true $\Pi_1$ sentence has rank $1$: a one-state machine that never halts satisfies $\text{Halts}(M) \leftrightarrow \neg A$ semantically. A placement is a machine together with a proof of the equivalence.

## Results

### Lower bounds

If $T$ proves the classification of the five-state machines (the $\mathrm{BB}(5)$ proof is in Coq; the bbchallenge team states informally that its deciders translate into $\mathrm{PA}$, but this is not in print), then $n_T(A) \geq 6$ whenever $T$ does not decide $A$. For $\Sigma_1$-sound $T$, a general lower bound of $n+1$ holds iff $T$ proves the value of $\mathrm{BB}(n)$, so the floor rises only with Busy Beaver knowledge. Sentences of arbitrarily large rank exist (Rosser sentences over extensions of $T$ that decide all small machines), but for every conjecture that arose independently of this question no lower bound above $6$ is known and no technique for one is known. Everything in the ladder is an upper bound.

### Ceiling

If $\mathrm{ZF}$ is $\Sigma_1$-sound, $\mathrm{ZF}$ cannot prove the value of $\mathrm{BB}(n)$ for $n \geq 432$, because a 432-state machine halts iff $\mathrm{ZF}$ (without regularity) is inconsistent (Wade, Aug 2025); Wade's repository reports 393 states at the Aug 2026 commit we use, unreviewed. For $\mathrm{PA}$ the figure is 372 (House 2026). None of these machines has a correctness proof. Consistency of $\mathrm{ZF}$ alone is not enough for the ceiling theorem: $T^* = \mathrm{PA} + \neg\text{Con}(\mathrm{PA})$ is consistent if $\mathrm{PA}$ is, has $n_{T^*}(\text{Con}(T^*)) = 1$, and proves $\mathrm{BB}(1) = 1$.

### Placements

Hand-built two-symbol machines with complete Lean proofs of their blank-tape halting equivalences, designed around travelling-hole copies and pointer counters:

| Problem | States | Lean proof |
|---|---:|---|
| Legendre | 26 | `lean/BBRank/Legendre26/Halts.lean` |
| Oppermann | 28 | `lean/BBRank/Oppermann28/Halts.lean` |
| No odd perfect number | 29 | `lean/BBRank/OddPerfect29/Halts.lean` |
| No odd multiperfect number ($n \mid \sigma(n)$ for odd $n > 1$) | 31 | `lean/BBRank/OddMultiperfect31/Halts.lean` |
| No quasiperfect number ($\sigma(n)=2n+1$; the proof states the odd case, and every quasiperfect number is odd) | 30 | `lean/BBRank/Quasiperfect30/Halts.lean` |
| No odd almost-perfect number other than 1 ($\sigma(n)=2n-1$) | 30 | `lean/BBRank/AlmostPerfect30/Halts.lean` |
| Lemoine (every odd $n > 5$ is $p + 2q$) | 29 | `lean/BBRank/Lemoine29/Halts.lean` |
| Goldbach's other conjecture has only two exceptions (every odd $n \ge 3$ except 5777 and 5993 is $p + 2a^2$) | 42 | `lean/BBRank/GoldbachOther42/Halts.lean` |
| Weak Collatz | 43 | `lean/BBRank/WeakCollatz43/Halts.lean` |
| Brocard | 51 | `lean/BBRank/Brocard51/Main.lean` |
| Markov uniqueness | 65 | `lean/BBRank/Markov65/Halts.lean` |
| Zaremba (bound 5) | 76 | `lean/BBRank/Zaremba76/ContinuedFraction.lean` |
| Giuga | 82 | `lean/BBRank/Giuga82/Statement.lean` |

Earlier implementations and diagnostic countertraces are retained in the artifact for reproducibility; the paper's placement tables report the smallest verified machine per problem.

Legendre 26, Oppermann 28 and Giuga 82 are the verified 29, 29 and 83 tables with states identified whose rows are never both read in any reachable configuration (a state read only on 0 merged with one read only on 1; in the primality core the tests of the blocks 1 and 2 are dead once the search has passed 3), the freed rows serving a new blank-tape boot; from the boot on they run step for step with their predecessors, and their proofs are the predecessors' on renamed indices with new boot certificates. Lemoine 29 removes the 31's prime-exit state (the exit steps into the core's entry, which reads the next block or the blank) and replaces the double copy by the iterated inverse of the failure action. Generators: `tools/hand_next_primes.py`, `tools/hand_next.py`, `problems/giuga/hand_giuga_next.py`; tests `tests/test_primes_next.py`, `tests/test_lemoine_next.py`, `tests/test_giuga_next.py`. `tools/deadrows.py` finds such identifications in any stored table; Zaremba 76 has none left and needs a structural redesign to shrink.

Oppermann and Lemoine reuse the Legendre design's primality gadget. Oppermann is Legendre's machine with a half-rate copy: the quarter-square intervals $(\lfloor k^2/4\rfloor, \lfloor (k+1)^2/4\rfloor)$ are exactly the half-intervals $(n^2-n, n^2)$, $(n^2, n^2+n)$. Lemoine tests both blocks of $1^p\,0\,1^q$ with one gadget, reading which block was tested from the tape at the exits. Their blank-tape behaviour is also tested against reference implementations (`tests/test_hand_primes.py`, `python -m bb.check`).

Zaremba and Giuga are the two newest designs. Zaremba runs Euclid's algorithm by mirrored unary subtraction with a five-cell quota; its proof exports the conventional statement (coprime $b/d$ with some finite continued-fraction expansion bounded by 5, the trailing-1 expansion included). Giuga replaces the power sum by the two prime-divisor conditions, and `lean/BBRank/Giuga/Arithmetic.lean` proves that equivalence with finite-field power sums. Both halving targets from the reduction work are met: 187 → 82 (56.1%) and 153 → 76 (50.3%).

The four current tested searches are compilations with Wade's TMBuilder. Their concrete-table halting equivalences remain unproved:

| Problem | States | Status |
|---|---:|---|
| Lehmer's totient problem | 129 | Tested |
| Fermat's Last Theorem | 167 | Tested explicit search for a resolved theorem |
| Perfect cuboid | 192 | Tested |
| Erdős–Straus | 198 | Tested |

### Verification

The thirteen endpoint files above prove the actual transition tables, including initialization, unbounded arithmetic loops, and positive machine-time progress. No sampled merge correctness is assumed. `lean/BBRank/Verified.lean` guards their transitive dependencies, permitting only `propext`, `Classical.choice`, and `Quot.sound`; any other dependency, including `sorryAx` and `Lean.ofReduceBool`, fails the check. The finite table and boot certificates are decided by the kernel (`decide!`), not by native evaluation, so the proofs do not trust Lean's compiler; unbounded behaviour is proved by induction. The verified predecessors kept in the artifact still use `native_decide`. Python tests separately check exact table reproduction, finite contracts, and genuine halt paths.

The four tested compilations still need arithmetic correctness and actual-table proofs. These equivalences verify the encodings, not the conjectures themselves. Archived material outside the current endpoints includes a historical placeholder; use `BBRank.Verified` or the direct proof targets for the release audit. The formal foundation is Lean with Mathlib and the stated axioms; the development does not include a formal Lean-to-ZF proof translation.

## Assumptions

- **A1 (model)**: Single tape, two symbols, blank initial tape, halt on an undefined transition, bbchallenge step counting. Multi-symbol machines are recorded in their own domain $\mathrm{BB}(n,k)$ and never compared with two-symbol counts.
- **A2 (form)**: Placeable iff $T$-provably equivalent to a $\Pi_1$ sentence. An existence statement is discussed through its negation. $\Pi_2$ and higher formulations have no counterexample search; a beeping analogue ($\mathrm{BBB}$) is sketched in the paper but not developed.
- **A3 (bounds)**: Verified/proved placements give upper bounds; tested or claimed machines are candidate bounds until their equivalences are established. No listed state count is a minimum-state claim. The only general lower bound is $6$, and it applies to sentences $T$ does not decide, which for an open conjecture is itself unknown.
- **A4 (meaning)**: A placement says $\mathrm{BB}(n)$ decides $A$ in principle, for $\Sigma_1$-sound $T$. Running $M_A$ for $\mathrm{BB}(n)$ steps is not possible for any $n \geq 6$.
- **A5 (soundness)**: Where more than consistency is needed (decision theorem, ceiling, one direction of rigidity), the assumption is $\Sigma_1$-soundness of $T$. $\Pi_1$-soundness is automatic for consistent extensions of $\mathrm{PA}$ and is not an assumption.
- **A6 (labels)**: *verified* = machine-checked proof of $\text{Halts}(M) \leftrightarrow \neg A$; *proved* = written proof, not machine-checked; *tested* = simulator checks against a reference implementation plus rigged variants with known answers; *claimed* = a machine with an informal argument or none. *historical* marks superseded entries.
- **A7 (equivalence)**: The reduction must be an equivalence, not an implication.

## What cannot be placed

| Problem | Form | Excluded by | Escape hatch |
|---|---|---|---|
| Collatz (every $n$ reaches $1$) | $\Pi_2$ | A2 | The cycle-only "weak Collatz" is $\Pi_1$ (verified at 43); no $\Pi_1$ form of the full statement is known |
| Twin prime, Polignac, infinitely many primes of a given form | $\Pi_2$ | A2 | no $\Pi_1$ form known |
| $\mathrm{P} \neq \mathrm{NP}$ | $\Pi_2$ | A2 | no $\Pi_1$ form known |
| $abc$ (general form) | $\Pi_3$ | A2 | explicit-constant versions are $\Pi_1$ |
| Irrationality of a specific computable constant | $\Pi_2$ as stated | A2 | none known |
| Normality of $\pi$ | $\Pi_3$ | A2 | none known |
| CH, large cardinals, statements about AC | not arithmetical | A2 | only via $\text{Con}(\mathrm{ZF} + X)$ machines |
| Navier-Stokes, Hodge, Yang-Mills, BSD | no known low-complexity arithmetic form | A2 | open per problem |
| Finite problems ($R(5,5)$, Moore graph of degree 57) | decidable by a bounded computation | A4 | trivially placeable, uninformative |
| $\mathrm{BB}(n) \leq b$ for fixed $n,b$ | $\Pi_1$ | placeable | a machine running all $n$-state machines past step $b$; none built |

## Repository layout

```
ROADMAP.md             status board, designs in progress, candidate problems, rejected ideas
LADDER.md              local generated leaderboard, ignored (python -m bb.ladder)
LICENSE                MIT for original contributions, excluding paper/
licenses/README.md     upstream provenance and license scope
licenses/              upstream license texts retained for incorporated material
tests/                 portable pytest suite; optional Rust integration checks
paper/                 tracked paper sources, bibliography, and generated main.pdf
data/literature.yaml   published placements; never mixed with ours
problems/<name>/       one directory per problem
  problem.yaml         statement, form, placements with checks (drives LADDER.md and bb.check)
  reference.py         the search algorithm in Python, with self-checks
  <name>_tme.py        the TMBuilder register program; `--check` runs its rigs
  hand_<name>.py       regenerates a hand-built table (through tools/hand.py, or standalone as for giuga/zaremba)
  hand_<name>_next.py  regenerates the current smaller table, where the problem has one
  DESIGN.md            tape layout and read-domain rationale for standalone hand builders
  <name>.nql           the earlier NQL program, where one exists
  machines/            every compiled or assembled machine for the problem
src/bb/                tooling (pip install -e .)
  tm.py                two-symbol simulator, bbchallenge format, canonical form
  nqltm.py             loader and simulator for compiler-named .tm files
  nql.py               compile NQL via resources/metamath-turing-machines
  tme.py               TMBuilder scaffolding: program helpers, export, decode, rig harness
  native.py            run a machine with tools/tmrun when built, else in Python
  asm.py               assembler for multi-symbol block machines, simulator, Lean export
  check.py             behavioral checks driven by problem.yaml   (python -m bb.check [names])
  ladder.py            LADDER.md generator
  shapes.py            Lean shape lemmas for every state of an assembled machine
  minimize.py          exact state minimization (partition refinement)
  tm_to_lean.py        two-symbol .tm to Lean module
  repo.py              paths and problem.yaml loader
tools/
  hand.py              hand-built two-symbol machines around the Goldbach primality gadget
  hand_next.py         Lemoine 29 (standalone copy of the hand.py helpers)
  hand_next_primes.py  Legendre 26 / Oppermann 28 and the identification + boot search
  deadrows.py          generic search for identifiable half-read states in a stored table
  boot_search.py       half-merges and blank-tape boots for the hand machines (free rows, seeded targets)
  tmrun/tmrun.rs       native .tm simulator (Rust); built on first use by bb.native
  tmbuilder-nested-label.patch   one-line fix to the pinned TMBuilder (see References / Code)
  cfg156.py            static control-flow graph of the compiled Markov machine
  gen_nodes156.py      emits lean/BBRank/Markov/Nodes156.lean from the graph
  gen_loops156.py      emits lean/BBRank/Markov/Loops156.lean
  gen_segments156.py   emits lean/BBRank/Markov/Segments156.lean
  gen_steps156.py      emits lean/BBRank/Markov/Steps156.lean
  trace156.py          the earlier trace-based enumeration (Table156.lean)
lean/                  Lake project `bb_rank` over Mathlib
  BBRank/Core/       machine models and the machine-generic framework lemmas
  BBRank/Markov/     the Markov development; see paper Appendix B for the module map
  BBRank/Brocard/    verified 114-state refinement
  BBRank/Brocard98/  verified 98-state refinement (fourth-hit halt, flag-free square test, `w` as the product scratch)
  BBRank/OddPerfect/ verified 121-state refinement
  BBRank/OddPerfect116/ verified 116-state refinement (same program, three redundant resets removed)
  BBRank/OddPerfect96/ verified 96-state refinement (divisors counted down, flag-free modulus, five registers)
  BBRank/Legendre97/ verified 97-state refinement (no flags or counters; a prime leaves the candidate loop)
  BBRank/Markov65/   verified 65-state binary gap search and actual-table proof
  BBRank/Markov140/  verified 140-state refinement (no flag; d and d0 rebuilt by the loops that consume them)
  BBRank/WeakCollatz/ verified 101-state refinement (shortcut map, steps = n; the completeness proof uses Mathlib's minimalPeriod)
  BBRank/Legendre/   verified 129-state refinement
  BBRank/Legendre29/ verified hand-built 29-state machine
  BBRank/Legendre26/ verified 26-state machine (Legendre29 with three identified states)
  BBRank/Oppermann29/ verified hand-built 29-state machine (Legendre29 with a half-rate copy)
  BBRank/Oppermann28/ verified 28-state machine (Oppermann29 with one identified state)
  BBRank/Lemoine31/  verified hand-built 31-state machine (one gadget, two blocks)
  BBRank/Lemoine29/  verified 29-state machine (exit into the gadget entry, inverse-failure update)
  BBRank/Giuga/      power-sum and prime-divisor arithmetic equivalence
  BBRank/Giuga83/    verified 83-state table, both modular passes and full blank search
  BBRank/Giuga82/    verified 82-state table (Giuga83 with one identified state)
  BBRank/Zaremba76/  verified 76-state table: mirrored Euclid kernels, shared quota reset, CF form
  BBRank/OddPerfect29/ verified coordinated-routing 29-state machine
  BBRank/OddMultiperfect31/ verified 31-state odd multiperfect machine (OddPerfect29 with a wrap-around budget)
  BBRank/Quasiperfect30/ verified 30-state quasiperfect machine (OddPerfect29 with the capacity marker one cell out)
  BBRank/AlmostPerfect30/ verified 30-state odd almost-perfect machine (OddPerfect29 with the capacity marker one cell in)
  BBRank/OddPerfect30/ verified odd-only, copy-free hand-built 30-state predecessor
  BBRank/OddPerfect34/ verified fixed-span hand-built 34-state predecessor
  BBRank/OddPerfect43/ verified hand-built 43-state predecessor
  BBRank/Brocard51/ verified repaired hand-built 51-state machine
  BBRank/GoldbachOther42/ verified 42-state machine: Goldbach's other conjecture has no exception beyond 5777 and 5993
  BBRank/Brocard50/ archived failed design and Lean-proved reachable bad reset
  BBRank/WeakCollatz43/ verified persistent-counter hand-built 43-state machine
  BBRank/WeakCollatz51/ verified hand-built 51-state predecessor
  BBRank/Verified.lean the thirty-one two-symbol proofs and guarded axiom lists
assets/graphs/         rendered state graphs
resources/             third-party repositories, not committed (see References / Code)
papers/                reference PDFs, not committed
```


## Reproducing

Use Python 3.11 or newer and work from a source checkout: `bb.repo` locates the sibling `problems/`, `tools/`, and `data/` directories. This is not a standalone wheel containing all machine artifacts. Each block below starts at the repository root.

```sh
python -m pip install -e ".[test]"
python -m pytest                  # core tests need no external compilers, Lean checkout, or Graphviz
python -m bb.ladder               # creates ignored local LADDER.md
```

The tests cover parsers, halt conventions, sparse/dense simulator agreement, state minimization, all placement counts, assembly reproduction, exact agreement of all thirty-one verified binary Lean tables (thirteen problems, current machines and their verified predecessors) with the stored machines, and metadata/rendering. When `rustc` is on PATH, integration tests compile the Rust simulator in a temporary directory and compare it with Python; only those integration cases skip when Rust is unavailable. Tests do not require the external compiler checkouts or generated documents. The full compiled behavioral rigs are separate and require the pinned/patched compilers listed under [References → Code](#code). For `method: hand`, `bb.check` reads the stored table, checks its state count, and runs its recorded blank-tape prefix; it does not run a write-only generator as a test or replace the seeded regression suite and Lean proof:

```sh
python -m bb.check markov          # rigs and the step budget for one problem
python -m bb.check                 # all problems; potentially long-running
```

Install Rust for large-budget checks. `bb.native` builds `tools/tmrun/tmrun.rs` with `rustc -O` when needed, rebuilding a stale executable. Without Rust it falls back to Python, which can be much slower for budgets of $10^8$–$10^{11}$ steps. Its optional timeout applies to the native simulation subprocess, not the in-process Python fallback.

```
cd lean
lake build BBRank.Verified        # thirty-one verified two-symbol machines (thirteen problems) and axiom checks
lake build                         # full library, including the historical Main349 placeholder
```

```
cd paper
make                               # main.pdf
```

Lean uses the version in `lean/lean-toolchain` and dependencies pinned in `lean/lake-manifest.json`; install elan first. Build the paper with a LaTeX installation containing `latexmk` and the packages listed in `paper/main.tex`. Graphviz is optional for `bb.viz`; without it the command emits DOT source only.

The generated compiled-machine Lean modules are produced, in order, by `python tools/cfg156.py`, `python tools/gen_nodes156.py`, then `gen_loops156.py`, `gen_segments156.py`, and `gen_steps156.py`. The hand lemmas for the flag-free subtraction loops of the 96-, 97- and 140-state machines (`Hand96`, `Hand97`, `Hand140`) come from `gen_hand.py`, which walks the loop's unit path and its underflow path in the CFG; Brocard's `Mul98` is the one hand-written loop file. The scripts retain their historical names but select `markov` (default), `markov140`, `weak_collatz101`, `brocard`, `brocard98`, `legendre`, `legendre97`, `oddperfect`, `oddperfect116`, or `oddperfect96` using the `BBPROB` environment variable and `tools/bbcfg.py`. The step paths in `gen_steps156.py` are problem-specific: adding another config entry alone does not establish a new correctness proof. For example, after emitting its machine table, Brocard's framework/abstract/iteration files are instantiated with `python tools/instantiate_framework.py Brocard M114 6 R8` (and `Brocard98 M98 4 R6` for the 98-state machine, whose break tower has depth 5; the script reads the break depth from the machine); `gen_regs.py` uses the corresponding `BBPROB` config. Regeneration overwrites generated modules, so use a clean worktree and inspect the diff.

The current hand-built tables are reproduced separately with `python problems/legendre/hand_legendre.py`, `python problems/oddperfect/hand_oddperfect29.py`, `python problems/weak_collatz/hand_weak_collatz43.py`, `python problems/brocard/hand_brocard51.py`, and `python problems/markov/hand_markov65.py`; the quasiperfect and odd almost-perfect tables with `python problems/quasiperfect/hand_quasiperfect30.py` and `python problems/almost_perfect/hand_almost_perfect30.py`, which derive them from the stored odd-perfect table; the odd multiperfect table with `python problems/odd_multiperfect/hand_odd_multiperfect31.py`; and the Goldbach's other conjecture table with `python problems/goldbach_other/hand_goldbach_other42.py`. Legendre's generator requires the pinned `resources/goldbach_tm` checkout; the frozen table, its Lean proof, and artifact tests do not. The archived `hand_brocard.py` reproduces the withdrawn 50-state design, not its verified repair. These generators write tables; use pytest and the Lean targets for validation, and inspect any regeneration diff.

The `.json` intermediates are ignored; `lean/lake-manifest.json` is the exception and must be tracked. Generated `.lean` files are included so checking the proofs does not require either external compiler. `Table156.lean` was produced from an earlier trace (`tools/trace156.py` writes `lean/cycles156.json`); its Lean emitter is not in the repository and nothing in the current proof depends on that historical module.

## Adding a problem

1. Write the statement as $\forall x\,P(x)$ with $P$ decidable, or file it in the excluded table with the assumption it violates.
2. Create `problems/<name>/` with `problem.yaml` and `reference.py`; the reference must self-check against a direct implementation of the statement.
3. Write the TMBuilder program `<name>_tme.py`, keeping registers few and every loop variable a count-down. Add rigs that halt on known instances, at least one probe, and a register trace. For a hand-built machine, add a builder to `tools/hand.py` instead, find merges and a boot with `tools/boot_search.py`, and add seeded regressions to `tests/`.
4. `python -m bb.check <name>`; `python -m bb.ladder`.
5. To verify: add `lean/BBRank/<Problem>/` following `Markov/`: conjecture, generated machine, register program as a state machine, refinement, main theorem.

## Side finding

The committed `2016-goldbach-yedidia-432/goldbach.nql` in O'Rear's repository has no `return;` in `main`, and under the current compiler falling off the end of `main` loops rather than halting (checked by rigging the Goldbach test to fail). The committed 432-state Goldbach machine therefore appears never to halt regardless of Goldbach. This has not been checked against the 2016 compiler and has not been reported upstream. It does not affect Leng's 25-state machine.


## References

### Papers

- Aaronson, S. The Busy Beaver Frontier. SIGACT News 51(3), 2020.
- Yedidia, A., Aaronson, S. A Relatively Small Turing Machine Whose Behavior Is Independent of Set Theory. Complex Systems 25(4), 2016.
- Riebel, J. The Undecidability of $\mathrm{BB}(748)$. Bachelor's thesis, Augsburg, 2023.
- Stérin, T., Woods, D. Hardness of busy beaver value $\mathrm{BB}(15)$. arXiv:2107.12475, 2021.
- The bbchallenge Collaboration. Determination of the fifth Busy Beaver value. arXiv:2509.12337.

### Code

- Leng, Y. goldbach_tm: a 25-state Goldbach machine verified in Lean 4, 2024.
- O'Rear, S. metamath-turing-machines: the NQL compiler; 748-state ZF and 744-state RH machines.
- Shunia, J. M. A 120-State Binary Turing Machine Equivalent to the Riemann Hypothesis. arXiv:2609.30306, 2026 (claimed).
- Wade, A. J. turing_machine_explorer: 432-state ZF machine and the TMBuilder compiler, 2025.

External repositories are installed under `resources/`. The revisions used for this work are listed below.

| Directory | Repository | Commit used |
|---|---|---|
| `resources/turing_machine_explorer` | https://codeberg.org/ajwade/turing_machine_explorer | `9c5c2e8` (2026-08-30) |
| `resources/metamath-turing-machines` | https://github.com/sorear/metamath-turing-machines | `0b8032c` (2025-10-22) |
| `resources/goldbach_tm` | https://github.com/lengyijun/goldbach_tm | `6cd2920` (2026-05-21) |

`bb.tme` uses TMBuilder; `bb.nql` uses the NQL compiler; `goldbach_tm` is used for comparison. The pinned TMBuilder commit has a one-line bug (`self_sequences` for `self.sequences`) on the branch that resolves nested labeled blocks, which every register program here exercises. Apply the patch after cloning:

```
cd resources/turing_machine_explorer
git checkout 9c5c2e8
git apply ../../tools/tmbuilder-nested-label.patch
cd ../..
```

The same commit reports a 393-state $\mathrm{ZF}$ machine in its usage block; the wiki-recorded 432 is at commit `33b3030`.

### Online references

- bbchallenge wiki: $\mathrm{BB}(6)$, Cryptids, Logical independence.

## License

[MIT License](LICENSE)
