# Goldbach's conjecture

Every even number ≥ 4 is a sum of two primes. Π₁: a counterexample is an even E with no such pair. See `problem.yaml` for placements.

## Calibration, not a record

The best known machine is Leng Yijun's hand-built **25-state** one, with a Lean proof (`resources/goldbach_tm`). This project's current compiled comparison has **113 states** and is **tested, not verified**; the earlier 166-state table remains a predecessor. The current ratio is 113/25, about 4.5×. This is calibration, not an improved Goldbach bound, and does not establish a universal compiler-overhead factor.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python, with the machine's own primitives; self-checks (primes below 40, witnesses for every even E ≤ 20, and that 11 is the first integer that is not a sum of two primes) |
| `goldbach113_tme.py` | Current 113-state compiled comparison; `--check` runs its own rigged variants |
| `machines/goldbach113_tme.tm` | Current tested comparison table, not a verified replacement for Leng's 25 |
| `goldbach_tme.py` | Earlier 166-state implementation; its step-1 rig must halt at 11 and its bound probe at E = 20 |
| `machines/goldbach_tme.tm` | Retained 166-state predecessor |
