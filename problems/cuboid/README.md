# Perfect cuboid

Is there a box with integer edges, integer face diagonals and integer space diagonal? Π₁: a counterexample to "no perfect cuboid" is such a box. Open; the smallest edge of any perfect cuboid exceeds 5·10¹¹. No prior machine placement is known to us. See `problem.yaml` for placements.

| File | Role |
|---|---|
| `reference.py` | the search in plain Python, with the machine's own primitives (squares by multiplication, square-testing by subtracting odd numbers); self-checks against `isqrt` and the known small answers |
| `cuboid192_tme.py` | Current 192-state two-symbol candidate, compiled with TMBuilder; tested, not Lean-verified |
| `machines/cuboid192_tme.tm` | Current tested table; its checks and budget are recorded in `problem.yaml` |
| `cuboid_tme.py` | Earlier 212-state implementation; its rigs require fewer of the four square conditions or stop at a bound probe |
| `machines/cuboid_tme.tm` | Retained 212-state predecessor |

The rigs need 10⁹–10¹⁰ steps, so they use the native simulator in `tools/tmrun`.
