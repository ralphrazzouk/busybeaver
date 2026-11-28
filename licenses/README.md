# Third-party notices

The root `LICENSE` applies to this project's original contributions. Upstream portions retain their own licenses; the root MIT grant does not replace those terms. This file and the accompanying license texts must travel with distributions that contain the corresponding material, including generated representations.

Paths below are relative to the repository root.

## O'Rear's NQL framework

- Upstream: https://github.com/sorear/metamath-turing-machines
- Revision used: `0b8032c` (see `README.md`).
- Copyright (c) 2016 Stefan O'Rear.
- License: MIT; full notice in `licenses/MIT-ORear.txt`.

The NQL-generated machines identified by `method: nql` in `problems/*/problem.yaml` incorporate the runtime framework from the compiler's `framework.py`. This includes the earlier Brocard, Legendre, Markov, odd-perfect-number, and Erdős–Straus machines and Lean representations derived from those tables. Compilation changes names and indices and combines the framework with this project's programs; it does not remove the upstream notice requirement. The full compiler checkout is an optional, ignored dependency under `resources/`.

## Leng Yijun's goldbach_tm

- Upstream: https://github.com/lengyijun/goldbach_tm
- Revision used: `6cd2920` (see `README.md`).
- License: Apache License 2.0; full text in `licenses/Apache-2.0.txt`.

The two-symbol model in `lean/BBRank/Core/Two.lean` follows and adapts the definitions in `GoldbachTm/Basic.lean` and `GoldbachTm/Tm25/TuringMachine25.lean`, which use mathlib's `Turing.Tape`. The local file records its modifications. The primality/divisor transition core is also reused and modified in `tools/hand.py`, the hand-built Legendre, Oppermann, Lemoine, odd-perfect, odd multiperfect, quasiperfect, odd almost-perfect, Goldbach's other conjecture, and Giuga generators and tables under `problems/`, and the corresponding `Legendre29`/`Legendre26`, `Oppermann29`/`Oppermann28`, `Lemoine31`/`Lemoine29`, `Giuga83`/`Giuga82`, `GoldbachOther42`, `OddMultiperfect31`, `Quasiperfect30`, `AlmostPerfect30`, and hand-built `OddPerfect*` Lean developments. (The Zaremba machine and its `Zaremba76` proof do not use this core.) In particular, `problems/giuga/hand_giuga.py` embeds adapted gadget rows with new prime/composite exits and a reused blank-entry row; its generated `machines/giuga_hand.tm` and `machines/giuga_next82.tm` and the `Giuga83`/`Giuga82` actual-table Lean proofs retain this provenance. Their modifications include new exits, odd-divisor routing, accumulator operations, capacity markers, reset paths, and blank-tape startup; the local symbolic proofs concern those modified tables, rather than asserting that the original Goldbach proof verifies them unchanged.

Distribute the adapted material and generated representations with this attribution and the Apache license; the project's MIT grant for original additions does not displace the upstream terms. The source repository attributes the underlying Goldbach machine to an anonymous 2016 construction; Leng's reduction and Lean verification are credited separately in the paper. The upstream checkout at the revision used here has no separate root `NOTICE` file. No claim is made that the authors of this project authored the upstream Goldbach machine or proof.

## Andrew James Wade's TMBuilder

- Upstream: https://codeberg.org/ajwade/turing_machine_explorer
- Revision used: `9c5c2e8` (see `README.md`).
- Copyright 2025 Andrew James Wade.
- License: MIT No Attribution (MIT-0); full text in `licenses/MIT-0-Wade.txt`.

The TMBuilder-generated machines incorporate its boot and register-instruction framework. `src/bb/tme.py` subclasses the upstream builder, and `tools/tmbuilder-nested-label.patch` fixes `self_sequences` to `self.sequences` in its nested-label handling. The full patched compiler is an optional, ignored dependency. MIT-0 does not require attribution; it is retained here to make provenance explicit.

## Lean and mathlib dependencies

Lean and the Lake dependencies are fetched separately using `lean/lean-toolchain` and `lean/lake-manifest.json`; their checkouts and build products under `lean/.lake/` are excluded. They retain their upstream licenses. This notice does not relicense dependency sources or artifacts that a downstream distributor chooses to bundle.

## Paper and references

The paper under `paper/` is excluded from the root MIT grant. The `papers/` directory contains local reference copies and is not distributed. Citations and links in the metadata do not imply ownership of the cited works or their machines.
