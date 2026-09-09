# The Busy Beaver rank

For a sentence $A$ and a theory $T$, the **Busy Beaver rank** $n_T(A)$ is the least number of states of a two-symbol Turing machine $M$ such that

$$
T \vdash \text{Halts}(M) \leftrightarrow \neg A.
$$

This repository holds the paper that defines and studies the rank (`paper/`), ten compiled candidate placements of $\Pi_1$ problems (`problems/`), their tooling (`src/bb/`, `tools/`), and Lean 4 halting-equivalence proofs for four of the compiled two-symbol machines: Brocard (114 states), odd perfect numbers (121), Legendre (129), and Markov (156). A separate Markov machine with 73 states and 11 symbols is also verified. The other six compiled placements are tested, not formally verified.

The paper sources and PDF are under `paper/`. Run `python -m bb.ladder` to generate `LADDER.md` from the placement metadata.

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

Ten $\Pi_1$ problems placed by one pipeline, register program to two-symbol machine with Wade's TMBuilder:

| Problem | states | previous best | note |
|---|---|---|---|
| Brocard | 114 | 323 (our NQL) | verified in Lean |
| No odd perfect number | 121 | 351 (our NQL) | verified in Lean using mathlib's `Nat.Perfect` |
| Legendre | 129 | 460 (our NQL) | verified in Lean |
| Weak Collatz | 141 | 124 (Stérin 2021) | calibration; does not improve |
| Lehmer's totient problem | 151 | none | new |
| Markov uniqueness | 156 | 349 (our NQL) | verified in Lean; also verified at 73 states, 11 symbols |
| Goldbach | 166 | 25 (Leng 2024) | calibration; does not improve |
| Fermat's Last Theorem | 211 | $< 400$ (Randels 1965) | resolved problem; calibration rung |
| Perfect cuboid | 212 | none | new |
| Erdős-Straus | 223 | 637 (our NQL) | previously above the $\mathrm{ZF}$ ceiling |

The two calibration rungs put the compiled route at 1.14 and 6.6 times the best published hand-built machine. These are two data points, not a bound on the other eight.

### Verification

The completed two-symbol proofs are `lean/BBLadder/Brocard/Refine114.lean`, `lean/BBLadder/OddPerfect/Refine121.lean`, `lean/BBLadder/Legendre/Refine129.lean`, and `lean/BBLadder/Markov/Refine156.lean`. Each connects the concrete blank-tape machine to its conjecture through instruction-site lemmas, loop summaries, program correctness, and a representation relation with a positive-step progress argument. `lean/BBLadder/Verified.lean` imports all four and pins their permitted axiom dependencies to `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`; introducing `sorryAx` fails that check. The default library build includes this module. `Lean.ofReduceBool` comes from `native_decide`, so native evaluation is part of the trust boundary. Python tests separately check that all four Lean tables reproduce the stored `.tm` artifacts.

The 73-state, 11-symbol Markov proof is in `lean/BBLadder/Markov/Refine.lean`. The unrelated historical `Markov/Main349.lean` still contains a placeholder and is not a verified placement. The six remaining TMBuilder machines need their own arithmetic proofs and refinements; reusable framework lemmas do not prove arbitrary compiler correctness. These equivalences verify the encodings, not the conjectures themselves.

## Assumptions

- **A1 (model)**: Single tape, two symbols, blank initial tape, halt on an undefined transition, bbchallenge step counting. Multi-symbol machines are recorded in their own domain $\mathrm{BB}(n,k)$ and never compared with two-symbol counts.
- **A2 (form)**: Placeable iff $T$-provably equivalent to a $\Pi_1$ sentence. An existence statement is discussed through its negation. $\Pi_2$ and higher formulations have no counterexample search; a beeping analogue ($\mathrm{BBB}$) is sketched in the paper but not developed.
- **A3 (bounds)**: Every entry is an upper bound unless a lower bound is stated. The only general lower bound is $6$, and it applies to sentences $T$ does not decide, which for an open conjecture is itself unknown.
- **A4 (meaning)**: A placement says $\mathrm{BB}(n)$ decides $A$ in principle, for $\Sigma_1$-sound $T$. Running $M_A$ for $\mathrm{BB}(n)$ steps is not possible for any $n \geq 6$.
- **A5 (soundness)**: Where more than consistency is needed (decision theorem, ceiling, one direction of rigidity), the assumption is $\Sigma_1$-soundness of $T$. $\Pi_1$-soundness is automatic for consistent extensions of $\mathrm{PA}$ and is not an assumption.
- **A6 (labels)**: *verified* = machine-checked proof of $\text{Halts}(M) \leftrightarrow \neg A$; *proved* = written proof, not machine-checked; *tested* = simulator checks against a reference implementation plus rigged variants with known answers; *claimed* = a machine with an informal argument or none. *historical* marks superseded entries.
- **A7 (equivalence)**: The reduction must be an equivalence, not an implication.

## What cannot be placed

| Problem | Form | Excluded by | Escape hatch |
|---|---|---|---|
| Collatz (every $n$ reaches $1$) | $\Pi_2$ | A2 | The cycle-only "weak Collatz" is $\Pi_1$ (placed at 124); no $\Pi_1$ form of the full statement is known |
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
LADDER.md              local generated leaderboard, ignored (python -m bb.ladder)
LICENSE                MIT for original contributions, excluding paper/
THIRD_PARTY_NOTICES.md upstream provenance and license scope
licenses/              upstream license texts retained for incorporated material
tests/                 portable pytest suite; optional Rust integration checks
paper/                 the paper: main.tex, sections/, references.bib, main.pdf (all committed)
data/literature.yaml   published placements; never mixed with ours
problems/<name>/       one directory per problem
  problem.yaml         statement, form, placements with checks (drives LADDER.md and bb.check)
  reference.py         the search algorithm in Python, with self-checks
  <name>_tme.py        the TMBuilder register program; `--check` runs its rigs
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
  tmrun/tmrun.rs       native .tm simulator (Rust); built on first use by bb.native
  tmbuilder-nested-label.patch   one-line fix to the pinned TMBuilder (see References / Code)
  cfg156.py            static control-flow graph of the compiled Markov machine
  gen_nodes156.py      emits lean/BBLadder/Markov/Nodes156.lean from the graph
  gen_loops156.py      emits lean/BBLadder/Markov/Loops156.lean
  gen_segments156.py   emits lean/BBLadder/Markov/Segments156.lean
  gen_steps156.py      emits lean/BBLadder/Markov/Steps156.lean
  trace156.py          the earlier trace-based enumeration (Table156.lean)
lean/                  Lake project `bb_ladder` over Mathlib
  BBLadder/Core/       machine models and the machine-generic framework lemmas
  BBLadder/Markov/     the Markov development; see paper Appendix B for the module map
  BBLadder/Brocard/    verified 114-state refinement
  BBLadder/OddPerfect/ verified 121-state refinement
  BBLadder/Legendre/   verified 129-state refinement
  BBLadder/Verified.lean four two-symbol proofs and guarded axiom lists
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

The tests cover parsers, halt conventions, sparse/dense simulator agreement, state minimization, all placement counts, assembly reproduction, all four verified binary Lean tables, and metadata/rendering. When `rustc` is on PATH, integration tests compile the Rust simulator in a temporary directory and compare it with Python; only those integration cases skip when Rust is unavailable. Tests do not require the external compiler checkouts or generated documents. The full behavioral rigs are separate and require the pinned/patched compilers listed under [References → Code](#code):

```sh
python -m bb.check markov          # rigs and the step budget for one problem
python -m bb.check                 # all problems; potentially long-running
```

Install Rust for large-budget checks. `bb.native` builds `tools/tmrun/tmrun.rs` with `rustc -O` when needed, rebuilding a stale executable. Without Rust it falls back to Python, which can be much slower for budgets of $10^8$–$10^{11}$ steps. Its optional timeout applies to the native simulation subprocess, not the in-process Python fallback.

```
cd lean
lake build BBLadder.Verified        # four completed two-symbol refinements and axiom checks
lake build                         # full library, including the historical Main349 placeholder
```

```
cd paper
make                               # main.pdf
```

Lean uses the version in `lean/lean-toolchain` and dependencies pinned in `lean/lake-manifest.json`; install elan first. Build the paper with a LaTeX installation containing `latexmk` and the packages listed in `paper/main.tex`. Graphviz is optional for `bb.viz`; without it the command emits DOT source only.

The generated Lean modules are produced, in order, by `python tools/cfg156.py`, `python tools/gen_nodes156.py`, then `gen_loops156.py`, `gen_segments156.py`, and `gen_steps156.py`. The scripts retain their historical names but select `markov` (default), `brocard`, `legendre`, or `oddperfect` using the `BBPROB` environment variable and `tools/bbcfg.py`. The step paths in `gen_steps156.py` are problem-specific: adding another config entry alone does not establish a new correctness proof. For example, after emitting its machine table, Brocard's framework/abstract/iteration files are instantiated with `python tools/instantiate_framework.py Brocard M114 6 R8`; `gen_regs.py` uses the corresponding `BBPROB` config. Regeneration overwrites generated modules, so use a clean worktree and inspect the diff.

The `.json` intermediates are ignored; `lean/lake-manifest.json` is the exception and must be tracked. Generated `.lean` files are included so checking the proofs does not require either external compiler. `Table156.lean` was produced from an earlier trace (`tools/trace156.py` writes `lean/cycles156.json`); its Lean emitter is not in the repository and nothing in the current proof depends on that historical module.

## Adding a problem

1. Write the statement as $\forall x\,P(x)$ with $P$ decidable, or file it in the excluded table with the assumption it violates.
2. Create `problems/<name>/` with `problem.yaml` and `reference.py`; the reference must self-check against a direct implementation of the statement.
3. Write the TMBuilder program `<name>_tme.py`, keeping registers few and every loop variable a count-down. Add rigs that halt on known instances, at least one probe, and a register trace.
4. `python -m bb.check <name>`; `python -m bb.ladder`.
5. To verify: add `lean/BBLadder/<Problem>/` following `Markov/`: conjecture, generated machine, register program as a state machine, refinement, main theorem.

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
