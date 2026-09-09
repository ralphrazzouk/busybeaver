# Legendre's conjecture

For every n ≥ 1 there is a prime strictly between n² and (n+1)². Π₁: a counterexample is an interval with no prime. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: a running candidate counter (2n candidates per interval, then skip the square), primality by trial division; self-checks |
| `legendre_tme.py` | **best 2-symbol machine: 129 states**, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs probe variants (halt after the n = 2 / n = 3 interval) and the real machine (no halt) |
| `legendre.nql` | the earlier NQL program (460 states); rigs in `problem.yaml` |
| `machines/legendre_tme.tm`, `machines/legendre.tm` | the compiled machines |
