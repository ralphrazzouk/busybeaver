# No odd perfect number

No odd n equals the sum of its proper divisors. Π₁: a counterexample is an odd perfect number. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: divisor sum by trial division; self-checks (even perfect numbers 6, 28, 496; sum-4 rig value 9) |
| `oddperfect_tme.py` | **best 2-symbol machine: 121 states**, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs variants comparing the divisor sum with constants (1 → n = 3, 4 → n = 9, 2 → never) and the real machine (no halt) |
| `oddperfect.nql` | the earlier NQL program (351 states); rigs in `problem.yaml` |
| `machines/oddperfect_tme.tm`, `machines/oddperfect.tm` | the compiled machines |
