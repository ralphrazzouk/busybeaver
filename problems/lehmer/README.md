# Lehmer's totient problem

Does φ(n) | n − 1 imply n is prime? Π₁: a counterexample is a composite n with φ(n) dividing n − 1. Open since 1932; any counterexample exceeds 10³⁰ and has at least 15 prime factors. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: φ by counting coprimes, coprimality and divisibility by repeated subtraction; self-checks against `math.gcd` and `%` |
| `lehmer_tme.py` | **best 2-symbol machine: 151 states**, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs the rigged variants and decodes the registers at each rigged halt |
| `machines/lehmer_tme.tm` | the compiled machine |

No NQL version: this problem was added after the switch to TMBuilder.
