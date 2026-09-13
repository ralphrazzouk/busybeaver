"""Reproduce the Lean-verified 65-state, two-symbol Markov gap-search machine.

For z>=2, T=3z-2, Q=T*x, and A=z*z-T*x*x>=0, the candidate test is A=u*(Q-u), where u=y-x. Decreasing strides Q-1,Q-3,... decide the lower-root hit without computing a discriminant or a square. A and Q are restored after nonhalting tests. Outer advancement saturates A-2Q at zero and then consumes T while growing Q; positive T rejects any saturated underflow before another hit test. A right capacity marker preserves the round-square extent, and its neighboring bit counts unordered hits. The complete table includes blank initialization and the actual second-hit halt. The full actual-table halting equivalence is proved in lean/BBRank/Markov65/Halts.lean; it does not assume the exploratory source-domain packing contracts.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine
from bb.minimize import write_nql


TABLE = """start = 1 R EXT_OLD_CAP 1 R start
scan_16 = 0 R GROW_FIRST 1 L scan_16
scan_18 = 1 R ADVANCE 1 L scan_18
scan_19 = 0 L scan_18 1 L scan_19
scan_27 = 0 L scan_16 1 L scan_27
scan_28 = 0 R SAT_A_END 1 R scan_28
ADVANCE = 0 L scan_27 0 R scan_28
scan_29 = 1 R GROW_NEXT 1 L scan_29
scan_30 = 0 L scan_29 1 L scan_30
SHIFT_LAST = 0 L ABORT_GROW_Q 0 L scan_30
SHIFT_SECOND = 0 L ABORT_GROW_Q 1 R SHIFT_LAST
SHIFT_FIRST = 0 L ABORT_GROW_Q 1 R SHIFT_SECOND
scan_31 = 1 R SHIFT_LAST 1 R scan_31
scan_32 = 1 R SHIFT_FIRST 1 R scan_32
scan_33 = 0 R scan_31 1 R scan_33
GROW_FIRST = 0 R scan_44 0 R scan_33
GROW_NEXT = 0 R PASS_END 0 R MODE_Z_SUFFIX
scan_38 = 1 R ROUND 1 L scan_38
ABORT_GROW_Q = 1 L scan_38 0 L ABORT_GROW_Q
ROUND = 0 R ROUND_QSEP 1 R ROUND
scan_41 = 0 R ADVANCE 1 L scan_41
scan_42 = 0 R INNER_UNIT 1 L scan_42
step_43 = 1 L REFILL 1 R INNER_UNIT
scan_44 = 0 R step_43 1 L scan_44
step_45 = 0 L REFILL_BACK_Z 0 L scan_44
step_47 = 0 L step_45 1 L step_47
A_CHECK = 1 L PASS_END 0 L step_47
CANDIDATE = 0 R A_CHECK 1 R CANDIDATE
scan_48 = 1 R INNER_UNIT 1 L scan_48
scan_49 = 0 L scan_48 1 L scan_49
scan_50 = 0 L scan_49 1 L scan_50
CONSUME = 0 L CAP_END 0 L scan_50
scan_51 = 1 R CONSUME 1 R scan_51
scan_52 = 0 R scan_51 1 R scan_52
scan_53 = 0 R scan_52 1 R scan_53
scan_54 = 0 R step_57 1 R scan_54
scan_55 = 0 R scan_54 1 R scan_55
step_56 = 0 L scan_59 0 R scan_55
step_57 = 0 L CAP_END 1 L step_56
INNER_UNIT = 1 L step_57 0 R scan_53
scan_58 = 0 L scan_42 1 L scan_58
scan_59 = 0 L scan_58 1 L scan_59
scan_62 = 1 L scan_41 1 L scan_62
scan_63 = 1 L scan_62 1 L scan_63
scan_64 = 0 L scan_63 1 L scan_64
scan_66 = 0 L scan_62 1 L scan_66
CAP_END = 1 R SEEK_HIT 1 L scan_64
HIT = 1 L EXT_BACK_GAP 1 R HALT
ROUND_QSEP = 0 R REFILL 1 R SEEK_HIT
REFILL = 1 R REFILL 1 L A_CHECK
REFILL_BACK_Z = 0 R GROW_NEXT 1 L REFILL_BACK_Z
MODE_Z_SUFFIX = 0 R Z_MODE 1 R MODE_Z_SUFFIX
Z_MODE = 0 R start 1 R scan_32
EXT_OLD_CAP = 1 R scan_16 1 R EXT_GAP
EXT_GAP = 0 R HIT 0 R HIT
EXT_BACK_GAP = 0 L EXT_BACK_A 1 L HIT_BACK_GAP
EXT_BACK_A = 0 L scan_30 1 L EXT_BACK_A
PASS_END = 0 L PASS_GROW_BACK 1 R CANDIDATE
PASS_GROW_BACK = 0 L scan_16 0 R ROUND
SEEK_HIT = 0 R SEEK_HIT 1 R HIT
HIT_BACK_GAP = 0 L HIT_BACK_GAP 1 L HIT_A_LAST
SAT_A_END = 0 L SAT_FIRST 1 R SAT_A_END
SAT_FIRST = 0 L scan_18 0 L SAT_SECOND
SAT_SECOND = 0 L scan_18 0 L scan_19
HIT_A_LAST = 0 R SAT_SECOND 1 L scan_66
"""


def build() -> NqlMachine:
    rows = [line.split() for line in TABLE.splitlines()]
    names = [row[0] for row in rows]
    if len(names) != 65 or len(set(names)) != 65:
        raise ValueError("expected 65 distinct states")
    index = {name: i for i, name in enumerate(names)}
    table = []
    for row in rows:
        if len(row) != 8 or row[1] != "=":
            raise ValueError(f"invalid table row: {row}")
        parsed = []
        for base in (2, 5):
            write, direction, target = row[base:base + 3]
            if write not in ("0", "1") or direction not in ("L", "R"):
                raise ValueError(f"invalid transition: {row}")
            parsed.extend((int(write), -1 if direction == "L" else 1, -1 if target == "HALT" else index[target]))
        table.append(tuple(parsed))
    return NqlMachine(names, table)


if __name__ == "__main__":
    out = ROOT / "problems/markov/machines/markov_hand65.tm"
    machine = build()
    write_nql(machine, str(out))
    print(f"wrote {out}: {machine.states} states")
