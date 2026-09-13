# Fermat's Last Theorem

a^n + b^n = c^n has no solution in positive integers with n ≥ 3. Resolved (Wiles 1994); kept as a calibration rung, since the only published placement is Randels' 1965 flowchart estimate of "under 400 states". Π₁: a counterexample is a tuple satisfying the equation. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python: bound B, exponents from `min_exp`, a^n hoisted out of the b and c loops, c loop cut off when c^n passes a^n + b^n; self-checks (finds 1+1=2 and 3²+4²=5², covers a full box of tuples) |
| `fermat167_tme.py` | Current 167-state two-symbol compiled search; tested, not Lean-verified; a calibration machine for a resolved theorem, not the rank of that theorem |
| `machines/fermat167_tme.tm` | Current tested table; its checks and budget are recorded in `problem.yaml` |
| `fermat_tme.py` | Earlier 211-state implementation; `--check` runs its rigged exponent variants and decodes the halting tuple |
| `machines/fermat_tme.tm` | Retained 211-state predecessor |

The rigs need 10¹⁰ steps, so they use the native simulator in `tools/tmrun`.
