"""Hand-built two-symbol machines around the 18-state primality gadget of the 25-state Goldbach machine.

The gadget: states 0..15, 18, 19 of Tm25 (anonymous 2016, reduced and verified by Leng). Enter state 0 on the leftmost 1 of a block 1^p (p >= 1) whose left neighbour is 0. It never reads the cell two to the left, never moves right of the block's right separator, and exits with the tape intact: state 20 on the block's last 1 if p is prime, state 16 somewhere inside the block if p is composite. States 16 and 20, and the transitions (0 on 0) and (9 on 1), are never used inside the test and are free.

Machines are written as dicts name -> (on0, on1) with (write, dir, next); next None = halt. `emit` writes the .tm format used across the repo.
"""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def tm25():
    src = (ROOT / "resources/goldbach_tm/GoldbachTm/Tm25/TuringMachine25.lean").read_text(encoding="utf-8")
    T = {}
    for m in re.finditer(r"\| ⟨\s*(\d+), _⟩, Γ\.(zero|one)\s*=> (none|some ⟨⟨\s*(\d+), by omega⟩, ⟨Turing\.Dir\.(left|right), Γ\.(zero|one)⟩⟩)", src):
        q = int(m.group(1)); s = 0 if m.group(2) == "zero" else 1
        T[(q, s)] = None if m.group(3) == "none" else (0 if m.group(6) == "zero" else 1, "L" if m.group(5) == "left" else "R", int(m.group(4)))
    return T


GADGET = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19]


def gadget_states():
    """The 18 gadget states as {name: (on0, on1)} with names g0..g19; exits go to 'prime' and 'comp'."""
    T = tm25()
    ren = {q: f"g{q}" for q in GADGET}
    ren[16] = "comp"; ren[20] = "prime"
    out = {}
    for q in GADGET:
        row = []
        for s in (0, 1):
            w, d, nq = T[(q, s)]
            row.append((w, d, ren.get(nq, f"UNUSED{nq}")))
        out[ren[q]] = tuple(row)
    # the two free entries are filled by the caller
    assert out["g0"][0][2] == "UNUSED22" and out["g9"][1][2] == "UNUSED21"
    return out


def legendre(boot=None, start="g0"):
    """Legendre's conjecture: a prime strictly between n^2 and (n+1)^2 for every n >= 1.

    Tape  1^B 0 1^m 0 1^a  with B = n + 1, m the candidate, and m + a + 1 = (n+1)^2 within interval n.
      composite: if a = 0 halt; else m += 1, a -= 1 (the m/a separator moves right).
      prime: the gadget's exit reads the m/a separator: fill it (m' = m + a + 1 = (n+1)^2, a composite extra
             candidate), walk back to B, B += 1, and copy the B old cells twice by a travelling hole:
             a' = 2B = 2(n+1), so m' + a' + 1 = (n+2)^2.
    The boot (free branches, found by search) must produce 11 0 1 0 11 or an equivalent configuration.
    """
    T = tm25()
    M = gadget_states()
    # the prime exit fills the separator and walks back over m' (that walk is H8's)
    for q in ("g2", "g3"):
        assert M[q][0][2] == "prime"
        M[q] = ((1, "L", "H8"), M[q][1])
    M["g9"] = (M["g9"][0], (0, "R", "g2"))            # unreachable inside the test; used by the boot
    # composite path
    M["comp"] = ((1, "R", "Y"), (1, "R", "comp"))     # walk right to the m/a separator, fill it (m += 1)
    M["Y"] = ((0, "R", None), (0, "L", "W"))          # a = 0: halt.  else a's first 1 becomes the separator (a -= 1)
    M["W"] = ((0, "R", "g0"), (1, "L", "W"))          # back over m to its left separator, enter the test
    # prime path, after the fill: H8 back over m', H9 back over B and B += 1 at the cell before it, then holes
    M["H2"] = ((0, "R", "g0"), (0, "R", "H3"))        # cell after the hole: 1 -> new hole; 0 -> done, enter the test on m'
    M["H3"] = ((0, "R", "H4"), (1, "R", "H3"))        # rest of B
    M["H4"] = ((0, "R", "H5"), (1, "R", "H4"))        # over m'
    M["H5"] = ((1, "R", "H6"), (1, "R", "H5"))        # over a', append one
    M["H6"] = ((1, "L", "H7"), (1, "L", "H7"))        # append the second (on1 unreachable)
    M["H7"] = ((0, "L", "H8"), (1, "L", "H7"))        # back over a'
    M["H8"] = ((0, "L", "H9"), (1, "L", "H8"))        # back over m'
    M["H9"] = ((1, "R", "H2"), (1, "L", "H9"))        # back over B to the hole (or the cell before B), fill it
    M["g0"] = (boot or (1, "L", "g7"), M["g0"][1])    # boot (found by search): 19 steps to 11 0 1 0 11
    return M, start


def oppermann(boot=None, start="H5"):
    """Oppermann's conjecture: for every n >= 2 a prime in (n^2 - n, n^2) and one in (n^2, n^2 + n).

    The open intervals between consecutive quarter-squares floor(k^2/4) = 1, 2, 4, 6, 9, 12, 16, ... are
    exactly these half-intervals (k >= 3), and interval k, from floor(k^2/4) to floor((k+1)^2/4), has
    floor((k-1)/2) candidates. Legendre's layout 1^L 0 1^m 0 1^a with m + a + 1 the interval's right
    end and its two paths, except that the prime path appends one cell per TWO cells of L (holes at
    L's even positions): a' = floor(L/2) with L = k during interval k, then L += 1, so the next
    interval gets floor(k/2) = floor(((k+1)-1)/2) candidates after the right end itself, a square or
    a pronic number (composite for n >= 2) kept as a harmless extra candidate. Halts iff an interval
    has no prime, i.e. iff Oppermann fails.
    Boot (free branches g0 on 0 and g9 on 1, found by tools/boot_search.py): 24 steps from the blank
    tape in H5 to a configuration of the run seeded with 111 0 1 0 11 (L = 3, m = 1, a = 2).
    """
    M = gadget_states()
    for q in ("g2", "g3"):
        assert M[q][0][2] == "prime"
        M[q] = ((1, "L", "H8"), M[q][1])
    M["g9"] = (M["g9"][0], (0, "R", "g18"))           # unreachable inside the test; used by the boot
    # composite path (Legendre's)
    M["comp"] = ((1, "R", "Y"), (1, "R", "comp"))     # walk right to the m/a separator, fill it (m += 1)
    M["Y"] = ((0, "R", None), (0, "L", "W"))          # a = 0: halt.  else a's first 1 becomes the separator (a -= 1)
    M["W"] = ((0, "R", "g0"), (1, "L", "W"))          # back over m to its left separator, enter the test
    # prime path: H8 back over m', H9 back over L and L += 1 at the cell before it, then holes at L's even cells
    M["H2"] = ((0, "R", "g0"), (1, "R", "H2b"))       # cell after the hole: 0 -> done, enter the test on m'
    M["H2b"] = ((0, "R", "g0"), (0, "R", "H3"))       # second cell after the hole: 1 -> new hole; 0 -> done
    M["H3"] = ((0, "R", "H4"), (1, "R", "H3"))        # rest of L
    M["H4"] = ((0, "R", "H5"), (1, "R", "H4"))        # over m'
    M["H5"] = ((1, "L", "H7"), (1, "R", "H5"))        # over a', append one
    M["H7"] = ((0, "L", "H8"), (1, "L", "H7"))        # back over a'
    M["H8"] = ((0, "L", "H9"), (1, "L", "H8"))        # back over m'
    M["H9"] = ((1, "R", "H2"), (1, "L", "H9"))        # back over L to the hole (or the cell before L), fill it
    M["g0"] = (boot or (0, "L", "g5"), M["g0"][1])    # boot (found by search): 24 steps from the blank tape in H5
    return M, start


def lemoine(boot=None, start="g19"):
    """Lemoine's (Levy's) conjecture: every odd n > 5 is p + 2q with p, q prime.

    Tape  1^p 0 1^q  with p + 2q = n; q runs 2, 3, ... and p down by 2, so p is odd (1 is composite
    to the gadget). Test p; if prime, test q; if both prime, next n. On either composite: q += 1 and
    p -= 2 by moving the separator left and erasing p's first cell -- p was 1 means every q has
    failed: HALT. Next n: n += 2 with q := 2 and p := n + 2 - 4 = p + 2q - 2, by a destructive copy
    of q (each of its cells, erased from the right, appends two cells to p's left end), then q := 2
    and the composite action p -= 2. 32 states as designed; MERGES pairs X5 (only read on 0) with CR
    (only read on 1): 31.
    Which block was tested is read from the exits: the prime exit at the block's right separator
    steps right and reads q's first cell (p was tested: enter the test on q as g0 would) or the blank
    (q was tested); the composite exit walks left to the block's left neighbour, and one cell further
    a 1 (p's last cell: q was tested) or a 0 (p was tested) tells the two composite paths apart.
    The boot (free branch g0 on 0, found by tools/boot_search.py): 29 steps from the blank tape in g19
    to a configuration of the run seeded with 11111 0 1 (n = 7, q = 1). g9 on 1 and X7 on 1 stay free.
    """
    M = gadget_states()
    for q in ("g2", "g3"):
        assert M[q][0][2] == "prime"
        M[q] = ((0, "R", "PR"), M[q][1])
    M["g9"] = (M["g9"][0], (0, "R", "g2"))            # unreachable inside the test and unused by the boot
    # prime exit: at the block's right separator, stepped right
    M["PR"] = ((0, "L", "X1"), (1, "R", "g1"))        # 1: q's first cell, test q (g0's own move); 0: both prime -> NEXT (X1 steps back onto q)
    # composite exit: q += 1, p -= 2, enter the test on p; HALT if p was 1
    M["comp"] = ((1, "L", "CL"), (1, "L", "comp"))    # left to the block's left neighbour; fill it
    M["CL"] = ((0, "R", "CR"), (0, "L", "F2"))        # 1: p's last cell (q tested): erase it, the separator moved left. 0: p tested
    M["CR"] = ((0, "R", "CR2"), (0, "R", "CR2"))      # undo the fill left of p  (on0 free)
    M["CR2"] = ((1, "L", "CL"), (1, "R", "CR2"))      # over p to the separator; fill it, then CL erases p's last cell
    M["F2"] = ((0, "R", "F3"), (1, "L", "F2"))        # left over p to the blank
    M["F3"] = ((0, "R", None), (0, "R", "g0"))        # erase p's first cell; p was 1 (nothing left): HALT
    # NEXT: destructive double copy of q onto p's left end, then q := 2 and the composite action
    M["X2"] = ((0, "R", "X7"), (0, "L", "X3"))        # q's last cell: erase; 0 (separator): q exhausted
    M["X3"] = ((0, "L", "X4"), (1, "L", "X3"))        # left over q's rest and the separator
    M["X4"] = ((1, "L", "X5"), (1, "L", "X4"))        # left over p; append
    M["X5"] = ((1, "R", "X6"), (1, "R", "X6"))        # append the second  (on1 free)
    M["X6"] = ((0, "R", "X1"), (1, "R", "X6"))        # right over p and the separator
    M["X1"] = ((0, "L", "X2"), (1, "R", "X1"))        # over q's rest to its end, step back
    M["X7"] = ((1, "L", "comp"), (1, "L", "comp"))    # q := 1 here, then comp fills the separator: q = 2, and p -= 2  (on1 free)
    M["g0"] = (boot or (1, "L", "X4"), M["g0"][1])    # boot (found by search): 29 steps from the blank tape in g19
    return M, start


def oddperfect():
    """No odd perfect number: sigma(n) != 2n for odd n.

    Tape  1^S 0 1^n 0 C.  C is a region of d cells holding a single 0, the pointer; the pointer at
    index 0 is the zero state.  Per divisor d (from n+1 down to 1):
      COUNT   for each 1 of n (travelling hole) move the pointer one cell left, wrapping to the end:
              afterwards its index is (-n) mod d, i.e. 0 iff d | n.
      EXAMINE C[0] = 1: d does not divide -> SHRINK.  C[0] = 0, C[1] = 1: d | n -> SUB.
              C[0] = 0 = C[1]: d = 1, the round is over -> FINAL.
      SHRINK  fill the pointer, zero C's last cell and C[0]: the zero state for d - 1.
      SUB     S -= d: each cell of C in turn is the hole (C[0] first); S loses its leftmost 1 per hole.
              S empty -> a sentinel 1 two cells left of S's end (sigma(n) > 2n); then shrink.
      FINAL   S = 1 exactly (1 was never subtracted, S started at 2n) -> HALT.  Else clear S and the
              sentinel, n += 2 at n's left end, and one hole pass over n rebuilds S = 2n and C = 1^n 0
              (d = n + 1 in the zero state... its pointer is at the far right, which is the zero state
              of the *previous* convention; n + 1 never divides n, so the first EXAMINE always shrinks).
    """
    M = {}
    # COUNT
    M["A"] = ((0, "R", "E0"), (0, "R", "B"))           # cell after the last hole: 1 -> new hole, 0 -> n done
    M["B"] = ((0, "R", "INC"), (1, "R", "B"))          # rest of n
    M["INC"] = ((1, "L", "INC2"), (1, "R", "INC"))     # over C to the pointer; fill it
    M["INC2"] = ((0, "R", "WRAP"), (0, "L", "RET1"))   # cell left of it: 1 -> new pointer; 0 (n/C separator) -> wrap
    M["WRAP"] = ((0, "L", "WR2"), (1, "R", "WRAP"))    # over C (all 1s) to its end
    M["WR2"] = ((0, "L", "WR2"), (0, "L", "RET1"))     # pointer at the far right.  (0-branch free)
    M["RET1"] = ((0, "L", "RET2"), (1, "L", "RET1"))   # back over C to the separator
    M["RET2"] = ((1, "R", "A"), (1, "L", "RET2"))      # back over n to the hole; refill
    # EXAMINE
    M["E0"] = ((0, "R", "E0b"), (1, "R", "E1"))
    M["E0b"] = ((0, "L", "CG1"), (1, "L", "Y1x"))      # d = 1 -> FINAL;  d | n -> SUB with C[0] the hole
    M["Y1x"] = ((0, "L", "Y1"), (0, "L", "Y1"))        # step off the hole C[0] onto the separator
    M["E1"] = ((1, "R", "SH1"), (1, "R", "E1"))        # to the pointer; fill it
    # SHRINK
    M["SH1"] = ((0, "L", "SH2"), (1, "R", "SH1"))      # to C's end
    M["SH2"] = ((0, "L", "SH2b"), (0, "L", "SH2b"))    # zero the last cell
    M["SH2b"] = ((0, "R", "SH3"), (1, "L", "SH2b"))    # back to the separator
    M["SH3"] = ((0, "L", "GN1"), (0, "L", "GN1"))      # zero C[0]
    M["GN1"] = ((0, "L", "GN2"), (1, "L", "GN1"))      # (at the separator) step over it
    M["GN2"] = ((0, "R", "A"), (1, "L", "GN2"))        # back over n to its first cell
    # SUB
    M["Y1"] = ((0, "L", "Y2"), (1, "L", "Y1"))         # from the hole left over C to the separator
    M["Y2"] = ((0, "L", "Y3"), (1, "L", "Y2"))         # over n
    M["Y3"] = ((0, "R", "X1"), (1, "L", "Y4"))         # S's last cell: 1 -> S >= 1;  0 -> S = 0 already, saturate
    M["Y4"] = ((0, "R", "Y5"), (1, "L", "Y4"))         # to S's left end
    M["Y5"] = ((0, "R", "X1"), (0, "R", "X1"))         # erase S's leftmost 1
    M["X1"] = ((0, "R", "X2"), (1, "R", "X1"))         # over S and the separator
    M["X2"] = ((0, "R", "X3"), (1, "R", "X2"))         # over n and the separator
    M["X3"] = ((1, "R", "ADV"), (1, "R", "X3"))        # over C to the hole; refill
    M["ADV"] = ((0, "L", "SH2"), (0, "L", "Y1"))       # next cell: 1 -> new hole;  0 -> C done, shrink
    # FINAL
    M["CG1"] = ((0, "L", "CG1"), (1, "L", "CG2"))      # left over the empty C to n
    M["CG2"] = ((0, "L", "CJ"), (1, "L", "CG2"))       # over n to S's last cell
    M["CJ"] = ((0, "R", "CLR2"), (0, "L", "CK"))       # S = 0 -> next n;  S >= 1: zero it, look left
    M["CK"] = ((0, "R", None), (0, "L", "CLR"))        # S was 1 -> HALT;  S >= 2 -> clear
    M["CLR"] = ((0, "R", "CLR2"), (0, "L", "CLR"))     # zero leftwards to a blank
    M["CLR2"] = ((0, "R", "CLR2"), (1, "L", "NL1"))    # right to n's first cell
    M["NL1"] = ((1, "L", "NL2"), (1, "L", "NL2"))      # n += 2 on the left; the second new cell is the first hole
    M["NL2"] = ((0, "R", "NX2"), (0, "R", "NX2"))
    # NEXT: hole pass over n: C += 1 (right end), S += 2 (left end)
    M["NX1"] = ((0, "L", "GN2"), (0, "R", "NX2"))      # cell after the hole: 1 -> new hole;  0 -> done
    M["NX2"] = ((0, "R", "NX2b"), (1, "R", "NX2"))     # over n to the separator
    M["NX2b"] = ((0, "R", "NX3"), (0, "R", "NX3"))     # step over C[0], the pointer
    M["NX3"] = ((1, "L", "NX4"), (1, "R", "NX3"))      # over C's 1s; append
    M["NX4"] = ((0, "L", "NX4b"), (1, "L", "NX4"))     # back over C's 1s to C[0]
    M["NX4b"] = ((0, "L", "NX5"), (0, "L", "NX5"))     # step over the separator
    M["NX5"] = ((0, "L", "NX6"), (1, "L", "NX5"))      # over n's right part to the hole
    M["NX6"] = ((0, "L", "NX7"), (1, "L", "NX6"))      # over n's left part to the separator
    M["NX7"] = ((1, "L", "NX8"), (1, "L", "NX7"))      # over S; append
    M["NX8"] = ((1, "R", "NX9"), (1, "R", "NX9"))      # append the second
    M["NX9"] = ((0, "R", "NX10"), (1, "R", "NX9"))     # over S
    M["NX10"] = ((1, "R", "NX1"), (1, "R", "NX10"))    # over n's left part to the hole; refill
    return M, "NL2"    # the blank tape: NL2's hole pass builds 11 0 1 0 01 (S = 2, n = 1, d = 2)


def brocard():
    """Brocard's problem: n! + 1 = m^2 has no solution with n >= 8.

    Tape  1^n 0 B.  B holds F = n! as F ones and two zeros, the pointers Q (index j - 1 before pass j)
    and P (index s + 1, s the sum so far).  F + 1 = m^2 iff F = 3 + 5 + ... + (2m - 1), so pass j adds
    2j + 1 to s: for each of the j - 1 cells left of Q (travelling hole) P moves right by 2, then P
    moves right by 3, then Q moves right by 1.  P landing exactly on B's last cell after a pass means
    F + 1 is a square: halt if n >= 8 (an 8-cell chain over n), else treat as overshoot.  Overshoot
    (P would leave B): F := (n + 1) F -- both pointers filled, B's last two cells zeroed so that a
    boundary 0 follows exactly F ones, n hole-copies of those F ones appended after the boundary, then
    the boundary filled, two ones appended, the n/B separator filled (n += 1) and the next three cells
    zeroed (the new separator, Q and P).  Boot: from the blank tape the finalize path with n = 0, F = 1.

    ARCHIVED FAILED DESIGN: HD/HE overshoot leaves the travelling hole unrestored. Brocard50/EarlyRounds.lean proves a bad reset reachable from blank tape; use problems/brocard/hand_brocard51.py for the separately verified 51-state repair. The description above records the intended algorithm, not correctness of this table.
    """
    M = {}
    # pass: the Q-block holes, each moving P right by 2
    M["HA"] = ((0, "R", "PF"), (0, "R", "HB"))          # cell after the last hole: 1 -> hole; 0 (Q) -> P += 3
    M["HB"] = ((0, "R", "HC"), (1, "R", "HB"))          # rest of the Q-block, to Q
    M["HC"] = ((1, "R", "HD"), (1, "R", "HC"))          # to P; fill it
    M["HD"] = ((0, "L", "NA"), (1, "R", "HE"))          # P+1: blank -> overshoot
    M["HE"] = ((0, "L", "NA"), (0, "L", "HF"))          # P+2: blank -> overshoot; else the new P
    M["HF"] = ((0, "L", "HG"), (1, "L", "HF"))          # back to Q
    M["HG"] = ((1, "R", "HA"), (1, "L", "HG"))          # back to the hole; refill
    # P += 3, then the exact check
    M["PF"] = ((1, "R", "PF2"), (1, "R", "PF"))         # to P; fill
    M["PF2"] = ((0, "L", "NA"), (1, "R", "PF3"))
    M["PF3"] = ((0, "L", "NA"), (1, "R", "PF4"))
    M["PF4"] = ((0, "L", "NA"), (0, "R", "PX"))         # the new P
    M["PX"] = ((0, "L", "EX0"), (1, "L", "QA"))         # P+1 blank -> exact
    # Q += 1 and back to B's start
    M["QA"] = ((0, "L", "QB"), (0, "L", "QB"))          # step off P  (on1 free)
    M["QB"] = ((1, "R", "QC"), (1, "L", "QB"))          # to Q; fill
    M["QC"] = ((0, "L", "QD"), (0, "L", "QD"))          # zero Q+1  (on0 free)
    M["QD"] = ((0, "R", "HA"), (1, "L", "QD"))          # to the separator, then B[0]
    # exact: n >= 8 ?
    M["EX0"] = ((0, "L", "EX1"), (0, "L", "EX1"))       # step off P  (on1 free)
    M["EX1"] = ((0, "L", "EX2"), (1, "L", "EX1"))       # over B to Q
    M["EX2"] = ((0, "L", "C1"), (1, "L", "EX2"))        # over B to the separator
    for i in range(1, 9):
        M[f"C{i}"] = ((0, "R", "NA0"), (1, "L", f"C{i+1}" if i < 8 else None))
    M["NA0"] = ((0, "R", "NA0"), (1, "R", "NA1"))       # n < 8: right over the blank to n, then to B's end
    M["NA1"] = ((0, "R", "NA2"), (1, "R", "NA1"))
    M["NA2"] = ((0, "R", "NA3"), (1, "R", "NA2"))       # over B's ones to Q
    M["NA3"] = ((1, "R", "NA4"), (1, "R", "NA3"))       # to P; fill it (as the overshoot paths do)
    M["NA4"] = ((0, "L", "NA"), (1, "R", "NA4"))        # to the blank after B
    # next n: F := (n+1) F
    M["NA"] = ((1, "R", "NC"), (1, "L", "NA"))          # (from the blank right of B; P already filled) left to Q; fill
    M["NC"] = ((0, "L", "ND"), (1, "R", "NC"))          # right to the blank
    M["ND"] = ((0, "L", "NE"), (0, "L", "NE"))          # zero the last cell
    M["NE"] = ((0, "L", "NF"), (0, "L", "NF"))          # and the one before: 1^F 0 0
    M["NF"] = ((0, "L", "NG"), (1, "L", "NF"))          # left over B to the separator
    M["NG"] = ((0, "R", "OA"), (1, "L", "NG"))          # left over n to the blank, then n[0]
    M["OA"] = ((0, "R", "FA"), (0, "R", "OB"))          # n-hole; 0 -> all copies done
    M["OB"] = ((0, "R", "OC"), (1, "R", "OB"))          # over n
    M["OC"] = ((0, "L", "OJ"), (0, "R", "OD"))          # cell after the last F-hole: 1 -> hole; 0 (boundary) -> F done
    M["OD"] = ((0, "R", "OE"), (1, "R", "OD"))          # to the boundary
    M["OE"] = ((1, "L", "OF"), (1, "R", "OE"))          # over the copies; append
    M["OF"] = ((0, "L", "OG"), (1, "L", "OF"))          # back to the boundary
    M["OG"] = ((1, "R", "OC"), (1, "L", "OG"))          # back to the F-hole; refill
    M["OJ"] = ((0, "L", "OK"), (1, "L", "OJ"))          # (from the boundary) over F to the separator
    M["OK"] = ((1, "R", "OA"), (1, "L", "OK"))          # over n to the n-hole; refill
    # finalize: boundary filled, two ones appended, separator filled, three zeros
    M["FA"] = ((1, "R", "FB"), (1, "R", "FA"))          # (from the separator) over F to the boundary; fill
    M["FB"] = ((1, "R", "FB2"), (1, "R", "FB"))         # over the copies; append
    M["FB2"] = ((1, "L", "FC"), (1, "L", "FC"))         # append the second  (on1 free)
    M["FC"] = ((1, "R", "FD"), (1, "L", "FC"))          # left over B to the separator; fill (n += 1)
    M["FD"] = ((0, "R", "FE"), (0, "R", "FE"))          # new separator
    M["FE"] = ((0, "R", "FF"), (0, "R", "FF"))          # Q
    M["FF"] = ((0, "L", "HA"), (0, "L", "HA"))          # P; then HA at Q reads 0 -> P += 3
    M["BOOT"] = ((1, "R", "FA"), (1, "R", "FA"))        # the blank tape: 1, boundary fill, two ones, then n = 1 and B = 0 0 1
    return M, "BOOT"


def weak_collatz():
    """Weak Collatz: no cycle of the shortcut map T other than 1 <-> 2, tested as: for each n >= 2, run at
    most n + 1 steps of T from n and halt if the value returns to n (a cycle's largest element returns
    to itself within its own value; see WeakCollatz/Program.lean).

    Tape  C 0 N 0 V  with each block a marker 1 followed by the value in unary: C = 1^(c+1) counts the
    steps left, N = 1^(n+1), V = 1^(v+1).
      STEP    pairs of v's cells are erased from the left; per pair one 1 is appended right after the
              marker (the halved value grows into the vacated cells).  Odd v: the marker-plus-t block is
              copied twice after a gap (travelling hole), the gap filled and the last cell erased:
              1 + 3q + 2 cells, i.e. v := 3q + 2.  Even v: the last pair's 1 is appended and v := q.
      COMPARE a pointer P in N (N's marker zeroed) advances one cell per cell of V (travelling hole);
              P reaching N's separator means v >= n: the next cell of V decides v = n (halt) or v > n.
              V exhausted first means v < n: next n.
      COUNT   c -= 1 at C's left end; C down to nothing means the n + 1 steps are done: next n.
      NEXT    N += 1, V erased, C cleared, and one hole pass over N copies it to both C and V.
    """
    M = {}
    # STEP
    M["V2"] = ((0, "L", "OA"), (0, "R", "V2b"))          # second cell: 0 -> v odd, all consumed
    M["V2b"] = ((0, "L", "E1"), (1, "L", "V3"))          # more v ?  0 -> v even, all consumed
    M["V3"] = ((0, "L", "V3"), (1, "R", "V3b"))          # left over the gap to t's last cell (or the marker)
    M["V3b"] = ((1, "R", "V4"), (1, "R", "V4"))          # append to t
    M["V4"] = ((0, "R", "V4"), (0, "R", "V2"))           # right over the gap to v's next cell; erase it (the pair's first)
    M["E1"] = ((0, "L", "E1"), (1, "R", "E2"))           # even: append the last pair's 1 ...
    M["E2"] = ((1, "L", "CI1"), (1, "L", "CI1"))         # ... and compare
    M["OA"] = ((0, "L", "OA"), (1, "L", "OB"))           # odd: left to the block (marker + t)
    M["OB"] = ((0, "R", "O2"), (1, "L", "OB"))           # to the N/V separator, then the marker
    M["O2"] = ((1, "R", "O9"), (0, "R", "O3"))           # cell after the last hole: 1 -> hole; 0 (gap) -> fill it
    M["O3"] = ((0, "R", "O4"), (1, "R", "O3"))           # over the block to the gap
    M["O4"] = ((1, "R", "O5"), (1, "R", "O4"))           # over the copies; append
    M["O5"] = ((1, "L", "O6"), (1, "L", "O6"))           # append the second
    M["O6"] = ((0, "L", "O7"), (1, "L", "O6"))           # back to the gap
    M["O7"] = ((1, "R", "O2"), (1, "L", "O7"))           # back to the hole; refill
    M["O9"] = ((0, "L", "O9b"), (1, "R", "O9"))          # (gap filled) over the copies to the end
    M["O9b"] = ((0, "L", "CI1"), (0, "L", "CI1"))        # erase the last cell: marker + 3q + 2
    # COMPARE
    M["CI1"] = ((0, "L", "CI3"), (1, "L", "CI1"))        # left over V to the separator
    M["CI3"] = ((0, "R", "CI4"), (1, "L", "CI3"))        # left over N to the C/N separator
    M["CI4"] = ((1, "R", "NG"), (0, "R", "CI5"))         # N's marker becomes P  (0-branch: boot only)
    M["CI5"] = ((0, "R", "CI6"), (1, "R", "CI5"))        # right over N to the separator
    M["CI6"] = ((0, "L", "Q8"), (0, "L", "Q8"))          # V's marker becomes the hole
    M["Q8"] = ((0, "L", "Q2"), (1, "L", "Q8"))           # left over V's done cells and the separator
    M["Q2"] = ((1, "R", "Q3"), (1, "L", "Q2"))           # left over N to P; fill
    M["Q3"] = ((0, "R", "Q5x"), (0, "R", "Q4"))          # next cell: 1 -> the new P; 0 (separator) -> v >= n
    M["Q4"] = ((0, "R", "Q6"), (1, "R", "Q4"))           # right over N to the separator
    M["Q6"] = ((1, "R", "Q7"), (1, "R", "Q6"))           # over V's done cells to the hole; fill
    M["Q7"] = ((0, "L", "F1"), (0, "L", "Q8"))           # next cell: 1 -> hole; 0 -> V exhausted: v < n
    M["F1"] = ((0, "L", "F2"), (1, "L", "F1"))           # (v < n) left over V to the separator
    M["F2"] = ((1, "L", "D3"), (1, "L", "F2"))           # left over N to P; fill; then count as usual
    M["Q5x"] = ((1, "R", "Q6x"), (1, "R", "Q5x"))        # (v >= n) over V's done cells to the hole; fill
    M["Q6x"] = ((0, "R", None), (1, "L", "D1"))          # next cell: 0 -> v = n: HALT;  1 -> v > n
    # COUNT
    M["D1"] = ((0, "L", "D3"), (1, "L", "D1"))           # left over V (from V's last cell)
    M["D3"] = ((0, "L", "D4"), (1, "L", "D3"))           # left over N to the C/N separator
    M["D4"] = ((0, "R", "NR"), (1, "L", "D4b"))          # C's last cell: 0 -> C used up, next n
    M["D4b"] = ((0, "R", "D5"), (1, "L", "D4b"))         # left over C to the blank
    M["D5"] = ((0, "R", "D6"), (0, "R", "D6"))           # erase C's first cell
    M["D6"] = ((0, "R", "D7"), (1, "R", "D6"))           # over C to the separator
    M["D7"] = ((0, "R", "D8"), (1, "R", "D7"))           # over N
    M["D8"] = ((0, "R", "V4"), (1, "R", "V4"))           # step over V's marker; V4 erases v[0]
    # NEXT
    M["NR"] = ((0, "R", "NR"), (1, "R", "NA"))           # right over the gap to N's marker
    M["NA"] = ((1, "R", "NC"), (1, "R", "NA"))           # over N to the separator; fill (n += 1)
    M["NC"] = ((0, "L", "ND"), (0, "R", "NC"))           # erase V
    M["ND"] = ((0, "L", "ND"), (1, "L", "NE"))           # back to N
    M["NE"] = ((0, "R", "NF"), (1, "L", "NE"))           # over N to the C/N separator
    M["NF"] = ((0, "R", "D8"), (0, "R", "NG"))           # cell after the last hole: 1 -> hole; 0 -> done, run
    M["NG"] = ((0, "R", "NI"), (1, "R", "NG"))           # over N
    M["NI"] = ((1, "L", "NJ"), (1, "R", "NI"))           # over the new V; append
    M["NJ"] = ((0, "L", "NK"), (1, "L", "NJ"))           # back to the separator
    M["NK"] = ((0, "L", "NL"), (1, "L", "NK"))           # over N to the hole
    M["NL"] = ((0, "L", "NM"), (1, "L", "NL"))           # over N's left part to the C/N separator
    M["NM"] = ((1, "R", "NN"), (1, "L", "NM"))           # over C to the blank; append
    M["NN"] = ((0, "R", "NO"), (1, "R", "NN"))           # over C
    M["NO"] = ((1, "R", "NF"), (1, "R", "NO"))           # over N to the hole; refill
    return M, "O5"      # boot (found by search): 95 steps from the blank tape to n = 3 with C = N = V = 1111


def merge_halves(M, start, used, needed=()):
    """Merge states that are only ever entered reading 0 with states only ever entered reading 1.

    `used` is the set of (state, symbol) pairs seen in a long run; `needed` lists pairs that are rare but
    reachable (halts, underflows) so they are not treated as free. A state whose 0-row is never read and a
    state whose 1-row is never read are combined into one state carrying the live row of each."""
    live = set(used) | set(needed)
    zero_only = [q for q in M if (q, 0) in live and (q, 1) not in live]
    one_only = [q for q in M if (q, 1) in live and (q, 0) not in live]
    ren = {}
    out = dict(M)
    for a, b in zip(zero_only, one_only):
        out[a] = (M[a][0], M[b][1])
        ren[b] = a
        del out[b]
    fix = lambda t: (t[0], t[1], ren.get(t[2], t[2]))
    out = {q: (fix(r[0]), fix(r[1])) for q, r in out.items()}
    return out, ren.get(start, start), list(zip(zero_only, one_only))


def emit(M, start, path):
    names = [start] + [n for n in M if n != start]
    lines = []
    for n in names:
        row = []
        for w, d, nq in M[n]:
            row += [str(w), d, "HALT" if nq is None else nq]
        lines.append(f"{n} = " + " ".join(row))
    Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8")
    return len(names)


def run(M, start, steps, tape=None, pos=0, watch=None):
    tape = dict(tape or {}); q = start; n = 0
    while n < steps:
        if watch: watch(n, q, tape, pos)
        w, d, nq = M[q][tape.get(pos, 0)]
        tape[pos] = w; pos += 1 if d == "R" else -1; n += 1
        if nq is None: return ("halt", n, tape, pos)
        q = nq
    return ("running", n, tape, pos)


def apply_merges(M, start, pairs):
    """Merge the given (zero_only, one_only) state pairs; see merge_halves, which found them from runs."""
    ren = {}
    out = dict(M)
    for a, b in pairs:
        out[a] = (M[a][0], M[b][1])
        ren[b] = a
        del out[b]
    fix = lambda t: (t[0], t[1], ren.get(t[2], t[2]))
    return {q: (fix(r[0]), fix(r[1])) for q, r in out.items()}, ren.get(start, start)


# state pairs found by merge_halves over long runs (one state only ever read on 0, the other only on 1)
MERGES = {
    "legendre": [],
    "oddperfect": [("Y1x", "WR2"), ("GN1", "SH2"), ("NL1", "SH3"), ("NL2", "Y5")],
    "brocard": [("QA", "QC"), ("EX0", "NA0"), ("NA4", "ND"), ("FB2", "NE"), ("BOOT", "FD")],
    "weak_collatz": [("V3b", "O9b"), ("E2", "CI6"), ("O5", "D5")],
    "oppermann": [],
    "lemoine": [("X5", "CR")],
}
BUILDERS = {"legendre": legendre, "oddperfect": oddperfect, "brocard": brocard, "weak_collatz": weak_collatz,
            "oppermann": oppermann, "lemoine": lemoine}


def build(which):
    M, start = BUILDERS[which]()
    return apply_merges(M, start, MERGES[which])


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "legendre"
    M, start = build(which)
    out = ROOT / f"problems/{which}/machines/{which}_hand{len(M)}.tm"
    print(which, len(M), "states ->", emit(M, start, out))
