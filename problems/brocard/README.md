# Brocard's problem

n! + 1 = m² only for n = 4, 5, 7. Π₁: a counterexample is an n ≥ 8 with n! + 1 a perfect square. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: f = n! incrementally, square test by subtracting consecutive odd numbers; self-checks against `isqrt` |
| `brocard_tme.py` | **best 2-symbol machine: 114 states**, the program compiled with Wade's TMBuilder via `bb.tme`; `--check` runs rigged variants that test from n = 4 / n = 5 (halt on 25 / 121) and the real machine (no halt) |
| `brocard.nql` | the earlier NQL program (323 states); rigs in `problem.yaml` |
| `machines/brocard_tme.tm`, `machines/brocard.tm` | the compiled machines |
