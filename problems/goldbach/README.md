# Goldbach's conjecture

Every even number ≥ 4 is a sum of two primes. Π₁: a counterexample is an even E with no such pair. See `problem.yaml` for placements.

## Calibration, not a record

The best known machine is Leng Yijun's hand-built 25-state one, with a Lean proof (`resources/goldbach_tm`). Ours is 166, the same compiler and the same style of program as our other placements, on a problem where a hand-built answer is known. The ratio, about 6.6×, is the honest overhead of the compiled pipeline.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python, with the machine's own primitives; self-checks (primes below 40, witnesses for every even E ≤ 20, and that 11 is the first integer that is not a sum of two primes) |
| `goldbach_tme.py` | the compiled machine (166 states) via `bb.tme`; `--check` runs the step-1 rig that must halt at 11 and a probe at E = 20 |
| `machines/goldbach_tme.tm` | the compiled machine |
