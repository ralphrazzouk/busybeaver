# Fermat's Last Theorem

a^n + b^n = c^n has no solution in positive integers with n ≥ 3. Resolved (Wiles 1994); kept as a calibration rung, since the only published placement is Randels' 1965 flowchart estimate of "under 400 states". Π₁: a counterexample is a tuple satisfying the equation. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python: bound B, exponents from `min_exp`, a^n hoisted out of the b and c loops, c loop cut off when c^n passes a^n + b^n; self-checks (finds 1+1=2 and 3²+4²=5², covers a full box of tuples) |
| `fermat_tme.py` | **best 2-symbol machine: 211 states**, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs the rigged exponent variants and decodes the halting tuple from the tape |
| `machines/fermat_tme.tm` | the compiled machine |

The rigs need 10¹⁰ steps, so they use the native simulator in `tools/tmrun`.
