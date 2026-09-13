# Erdős–Straus conjecture

For every n ≥ 2, 4/n = 1/x + 1/y + 1/z in positive integers. Π₁: a counterexample is an n with no solution in the (finite) search range. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the multiplication-free search in plain Python (denominator and numerator linear in y, range A ≤ nx); checked against brute force for n = 2..60 |
| `erdos_straus198_tme.py` | Current 198-state two-symbol candidate, compiled with TMBuilder; tested, not Lean-verified |
| `machines/erdos_straus198_tme.tm` | Current tested table; its checks and budget are recorded in `problem.yaml` |
| `erdos_straus_tme.py` | Earlier 223-state implementation; `--check` runs its probes, never-record variant, finite unrigged run, and register trace |
| `erdos_straus.nql` | the earlier NQL program (637 states, three multiplications); rigs in `problem.yaml` |
| `machines/erdos_straus_tme.tm`, `machines/erdos_straus.tm` | the compiled machines |
