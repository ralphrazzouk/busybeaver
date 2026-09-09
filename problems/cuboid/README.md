# Perfect cuboid

Is there a box with integer edges, integer face diagonals and integer space diagonal? Π₁: a counterexample to "no perfect cuboid" is such a box. Open; the smallest edge of any perfect cuboid exceeds 5·10¹¹. No prior machine placement is known to us. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python, with the machine's own primitives (squares by multiplication, square-testing by subtracting odd numbers); self-checks against `isqrt` and the known small answers |
| `cuboid_tme.py` | **best 2-symbol machine: 212 states**, compiled with Wade's TMBuilder via `bb.tme`; `--check` runs variants requiring fewer of the four conditions (which halt on known triples) and a bound probe |
| `machines/cuboid_tme.tm` | the compiled machine |

The rigs need 10⁹–10¹⁰ steps, so they use the native simulator in `tools/tmrun`.
