# Lehmer's totient problem

Does φ(n) | n − 1 imply n is prime? Π₁: a counterexample is a composite n with φ(n) dividing n − 1. Open since 1932; any counterexample exceeds 10³⁰ and has at least 15 prime factors. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the algorithm in plain Python: φ by counting coprimes, coprimality and divisibility by repeated subtraction; self-checks against `math.gcd` and `%` |
| `lehmer129_tme.py` | Current 129-state two-symbol candidate, compiled with TMBuilder; tested, not Lean-verified |
| `machines/lehmer129_tme.tm` | Current tested table; its checks and budget are recorded in `problem.yaml` |
| `lehmer_tme.py` | Earlier 151-state implementation; `--check` runs its rigged variants and decodes the registers at each rigged halt |
| `machines/lehmer_tme.tm` | Retained 151-state predecessor |

No NQL version: this problem was added after the switch to TMBuilder.
