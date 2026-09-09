# Erdős–Straus conjecture

For every n ≥ 2, 4/n = 1/x + 1/y + 1/z in positive integers. Π₁: a counterexample is an n with no solution in the (finite) search range. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the multiplication-free search in plain Python (denominator and numerator linear in y, range A ≤ nx); checked against brute force for n = 2..60 |
| `erdos_straus_tme.py` | **best 2-symbol machine: 223 states**, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs probe variants, a never-record variant that must halt, the real machine (no halt), and a register trace |
| `erdos_straus.nql` | the earlier NQL program (637 states, three multiplications); rigs in `problem.yaml` |
| `machines/erdos_straus_tme.tm`, `machines/erdos_straus.tm` | the compiled machines |
