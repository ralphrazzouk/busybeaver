"""Independent two-symbol Giuga search using unary division rings and the Tm25 prime gadget.

The unchanged default 83-state table is formally verified for the conventional power-sum Giuga conjecture by BBRank.Giuga83.halts_iff_not_giuga in lean/BBRank/Giuga83/Statement.lean, using the proved divisor-criterion equivalence in lean/BBRank/Giuga/Arithmetic.lean. Execution is proved on Core.Multi's infinite tape with the same halting event; no post-halt simulator write/move configuration is claimed. The actual overlays are handled symbolically, and native decisions are limited to the table and 24-step boot. See DESIGN.md for the proof modules, trust boundary, and historical finite measurements.

At a clean divisor entry (DIV on the first source cell) the tape is 1^q 0 1^n 0 C_d, with q=0, n>=2 and C_d a d-cell ring with a zero at its first cell and ones elsewhere. Divisors run from n down to 1. Division counts wraps into q; only a zero remainder calls the prime gadget on d. Composite d is skipped. For prime d, q=1 rejects the prime candidate n=d; otherwise q is reduced by one and tested modulo d and d-1. The first test also excludes square factors. Reaching d=1 accepts. Rejection clears scratch, increments n, and copies n to a fresh ring. All initialization is in the table.

The two diagnostic variants drop either the Korselt test or the exclusion of prime candidates. Neither is the conjecture machine. No compiler, implicit registers, external seed, or runtime oracle is used by the generated table.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine
from bb.minimize import write_nql


# Each row gives the zero and one transitions. The embedded g states adapt the anonymous 2016 / Leng Tm25 gadget; unused rows are totalized, not halting exits.
TABLE = """BOOT = 1 R BOOT1 1 R BOOT1
BOOT1 = 1 L COPY_LEFT 1 L COPY_LEFT
COPY_LEFT = 0 R COPY 1 L COPY_LEFT
COPY = 0 R INIT_RING 0 R COPY_N
COPY_N = 0 R COPY_APPEND 1 R COPY_N
COPY_APPEND = 1 L COPY_D 1 R COPY_APPEND
COPY_D = 0 L COPY_RESTORE 1 L COPY_D
COPY_RESTORE = 1 R COPY 1 L COPY_RESTORE
INIT_RING = 0 L DIV_BACK 0 L DIV_BACK
DIV_BACK = 0 L DIV_LEFT 1 L DIV_BACK
DIV_LEFT = 0 R DIV 1 L DIV_LEFT
DIV = 0 R DIV_RESULT 0 R DIV_RIGHT
DIV_RIGHT = 0 R D_INC 1 R DIV_RIGHT
D_INC = 1 L D_LEFT 1 R D_INC
D_LEFT = 0 R D_WRAP 0 L D_RET
D_WRAP = 0 L D_LAST 1 R D_WRAP
D_LAST = 0 L Q_BACK_D 0 L Q_BACK_D
D_RET = 0 L DIV_RESTORE 1 L D_RET
DIV_RESTORE = 1 R DIV 1 L DIV_RESTORE
Q_BACK_D = 0 L Q_BACK_NR 1 L Q_BACK_D
Q_BACK_NR = 0 L Q_BACK_NL 1 L Q_BACK_NR
Q_BACK_NL = 0 L Q_APPEND 1 L Q_BACK_NL
Q_APPEND = 1 R Q_RETURN 1 L Q_APPEND
Q_RETURN = 0 R Q_RESTORE 1 R Q_RETURN
Q_RESTORE = 1 R DIV 1 R Q_RESTORE
DIV_RESULT = 1 R DIV_ZERO 1 R SKIP_FILL
DIV_ZERO = 0 R HALT 1 L g0
SKIP_FILL = 1 R SHRINK_END 1 R SKIP_FILL
SHRINK_END = 0 L SHRINK_LAST 1 R SHRINK_END
SHRINK_LAST = 0 L SHRINK_LEFT 0 L SHRINK_LEFT
SHRINK_LEFT = 0 R SHRINK_FIRST 1 L SHRINK_LEFT
SHRINK_FIRST = 0 L CLEAR_N 0 L CLEAR_N
CLEAR_N = 0 L CLEAR_OVER_N 1 L CLEAR_N
CLEAR_OVER_N = 0 L CLEAR_Q 1 L CLEAR_OVER_N
CLEAR_Q = 0 R FIND_N 0 L CLEAR_Q
FIND_N = 0 R FIND_N 1 L DIV_LEFT
g0 = 1 R g1 1 R g1
g1 = 0 L SHRINK_END 1 R g2
g2 = 0 L PRIME_LEFT 1 R g3
g3 = 0 L PRIME_LEFT 0 L g4
g4 = 1 L SHRINK_END 1 L g5
g5 = 0 R g7 0 L g5
g6 = 0 L g8 0 L g7
g7 = 1 R g9 0 L g7
g8 = 0 R g9 0 L g8
g9 = 0 R g10 0 R g2
g10 = 1 R g10 0 R g11
g11 = 1 R g12 1 R g11
g12 = 0 L g14 0 L g13
g13 = 1 L g6 1 L g13
g14 = 0 L g15 1 L g14
g15 = 1 R g4 1 L g18
g18 = 1 R g19 1 L g18
g19 = 1 R g2 1 R g19

PRIME_LEFT = 0 R PRIME_ZERO 1 L PRIME_LEFT
PRIME_ZERO = 0 L PRIME_NSEP 0 L PRIME_NSEP
PRIME_NSEP = 0 L PRIME_N 1 L PRIME_NSEP
PRIME_N = 0 L PRIME_Q 1 L PRIME_N
PRIME_Q = 0 R DROP_Q 1 L PRIME_Q
DROP_Q = 0 R NONEMPTY 0 R NONEMPTY
NONEMPTY = 0 R REJECT_N 0 R MOD_Q
MOD = 0 R MOD_DONE_N 0 R MOD_Q
MOD_Q = 0 R MOD_N 1 R MOD_Q
MOD_N = 0 R M_INC 1 R MOD_N
M_INC = 1 L M_LEFT 1 R M_INC
M_LEFT = 0 R M_WRAP 0 L M_RET
M_WRAP = 0 L M_LAST 1 R M_WRAP
M_LAST = 0 L M_RET 0 L M_RET
M_RET = 0 L M_RET_N 1 L M_RET
M_RET_N = 0 L M_RET_Q 1 L M_RET_N
M_RET_Q = 1 R MOD 1 L M_RET_Q
MOD_DONE_N = 0 R MOD_RESULT 1 R MOD_DONE_N
MOD_RESULT = 0 R MOD_OK_END 1 R REJECT_D
MOD_OK_END = 0 R PHASE 1 R MOD_OK_END
PHASE = 0 L PHASE_MARK 0 L AFTER_MOD
PHASE_MARK = 1 L PHASE_SHRINK 1 L PHASE_SHRINK
PHASE_SHRINK = 0 L PHASE_LEFT 0 L PHASE_LEFT
PHASE_LEFT = 0 L MOD_TO_N 1 L PHASE_LEFT
MOD_TO_N = 0 L MOD_SCAN_N 1 L MOD_TO_N
MOD_SCAN_N = 0 L MOD_SCAN_Q 1 L MOD_SCAN_N
MOD_SCAN_Q = 0 R MOD 1 L MOD_SCAN_Q
AFTER_MOD = 0 L AFTER_RING 1 L AFTER_MOD
AFTER_RING = 0 L CLEAR_N 1 L AFTER_RING
REJECT_N = 0 R REJECT_D 1 R REJECT_N
REJECT_D = 1 R REJ_END 1 R REJECT_D
REJ_END = 0 R REJ_FLAG 1 R REJ_END
REJ_FLAG = 0 L REJ_SEP 0 L REJ_SEP
REJ_SEP = 0 L REJ_ERASE 1 L REJ_SEP
REJ_ERASE = 0 L REJ_N 0 L REJ_ERASE
REJ_N = 0 L REJ_Q 1 L REJ_N
REJ_Q = 0 R REJ_FIND 0 L REJ_Q
REJ_FIND = 0 R REJ_FIND 1 L NEW_N
NEW_N = 1 L COPY_LEFT 1 L COPY_LEFT
"""


# These overlays use symbol contracts, not rows merely unseen in a blank run. The second state in each pair is only entered on 1; the first is only entered on 0. See DESIGN.md for the individual call-site arguments.
HALVES = (
    ("BOOT1", "INIT_RING"),
    ("PRIME_NSEP", "DROP_Q"),
    ("DIV_BACK", "D_LAST"),
    ("CLEAR_N", "M_LAST"),
    ("MOD_TO_N", "SHRINK_LAST"),
    ("AFTER_MOD", "PHASE_SHRINK"),
    ("PHASE_MARK", "SHRINK_FIRST"),
    ("REJ_SEP", "PRIME_ZERO"),
)
ALIASES = {"BOOT": "g0", "NEW_N": "BOOT1", **{one: zero for zero, one in HALVES}}
ENTRY_SYMBOLS = {"BOOT": 0, "NEW_N": 0, "g0": 1,
                 **{zero: 0 for zero, _ in HALVES}, **{one: 1 for _, one in HALVES}}


def overlay(machine: NqlMachine) -> NqlMachine:
    """93 -> 83 states: one exact duplicate, blank entry in g0/0, eight disjoint-row pairs."""
    named = {}
    for name, row in zip(machine.names, machine.table):
        named[name] = [(row[b], row[b + 1], None if row[b + 2] == -1 else machine.names[row[b + 2]]) for b in (0, 3)]
    assert named["BOOT1"] == named["NEW_N"]
    named["g0"][0] = named["BOOT"][0]
    for zero, one in HALVES:
        named[zero][1] = named[one][1]
    names = ["g0"] + [name for name in machine.names if name != "g0" and name not in ALIASES]
    index = {name: i for i, name in enumerate(names)}
    table = []
    for name in names:
        row = []
        for write, direction, target in named[name]:
            row.extend((write, direction, -1 if target is None else index[ALIASES.get(target, target)]))
        table.append(tuple(row))
    assert len(names) == 83
    return NqlMachine(names, table)


def build(*, korselt=True, require_composite=True, reduced=True) -> NqlMachine:
    rows = [line.split() for line in TABLE.splitlines() if line.strip()]
    names = [row[0] for row in rows]
    if len(set(names)) != len(names):
        raise ValueError("duplicate state")
    index = {name: i for i, name in enumerate(names)}
    table = []
    for row in rows:
        if len(row) != 8 or row[1] != "=":
            raise ValueError(f"invalid row: {row}")
        parsed = []
        for base in (2, 5):
            write, direction, target = row[base:base + 3]
            if write not in ("0", "1") or direction not in ("L", "R"):
                raise ValueError(f"invalid transition: {row}")
            parsed.extend((int(write), -1 if direction == "L" else 1, -1 if target == "HALT" else index[target]))
        table.append(tuple(parsed))
    if not require_composite:
        row = table[index["NONEMPTY"]]
        table[index["NONEMPTY"]] = (0, 1, index["MOD_DONE_N"], *row[3:])
    if not korselt:
        # Shrink without installing a phase marker, then skip the second modular pass.
        row = table[index["PHASE_MARK"]]
        table[index["PHASE_MARK"]] = (0, -1, index["PHASE_SHRINK"], *row[3:])
        row = table[index["PHASE_LEFT"]]
        table[index["PHASE_LEFT"]] = (0, -1, index["CLEAR_N"], *row[3:])
    machine = NqlMachine(names, table)
    assert machine.states == 93
    return overlay(machine) if reduced else machine


if __name__ == "__main__":
    machine = build()
    out = Path(__file__).with_name("machines") / "giuga_hand.tm"
    write_nql(machine, str(out))
    print(f"wrote {out}: {machine.states} states")
