# Weak Collatz conjecture

The 3x+1 map has no cycle other than 1 → 4 → 2 → 1. Π₁: a counterexample is an (n, k) whose k-step orbit returns to n, with n ≥ 5. See `problem.yaml` for placements.

## Comparison with the literature

This rung does not beat the literature: Stérin's 124-state machine (unverified) is smaller than our 141. Together with Goldbach it is our second calibration point, and a much tighter one: 1.14× rather than 6.6×.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python, with the machine's own form of the map (halve and test parity in one pass; 3v+1 read off the half); self-checks against 3x+1 on 1..4999 |
| `weak_collatz_tme.py` | the compiled machine (141 states) via `bb.tme`; `--check` runs the three start-point rigs that must find the known cycle, plus a bound probe |
| `machines/weak_collatz_tme.tm` | the compiled machine |
