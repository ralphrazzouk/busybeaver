"""Hand-built two-symbol blank-tape machine for Lehmer's totient problem.

STATUS: work in progress, not a placement. The table is NOT correct yet: NEXT fails its seeded test (`harness.py`) for every n. Known cause: `scan` and `skip` already move one cell past the cell that ends the run, and several routines follow them with a redundant `step` (for example NX_B6 after NX_B5), so the head drifts by one. Fix each routine against seeded tapes in `harness.py` in order (NEXT, DIV, SHRINK, SIEVE, MV, FINAL) before wiring the next; only then generate a `.tm` and add a placement.

Halts iff some composite n has phi(n) | n - 1. phi(n) is produced as a unary block by the product formula applied as successive sieves: for each prime p | n a block of length L with p | L is replaced by one of length L - L/p (every p-th cell dropped). From L = n this yields phi(n), because the primes dividing n are distinct and each divides the block length when its turn comes.

Layout during the divisor loop, d = n, n-1, ..., 2:

    1^n 0 S 0^g 0 1 0 RING       S = 1^m (survivors so far), g >= 0 a gap of zeros, a lone 1 (the marker),
                                 RING = 1^(d-1) 0: the single 0 is the pointer; it advances right, wraps to RING[0];
                                 the zero state is the pointer at RING's last cell.

The marker lets every rightward walk from n find the ring by "over S's 1s, then over zeros, to the first 1", whatever the gap and whether RING[0] is the pointer. Routines:

  DIV      a hole travels through n, advancing the pointer once per cell: pointer back at the last cell <=> d | n.
  SHRINK   d does not divide n: RING := ring(d - 1).
  GADGET   d | n: fill the pointer and test 1^d for primality (Goldbach Tm25 core g0..g19, Apache-2.0 upstream).
  SIEVE    d = p prime: consume S from its right end, advancing the pointer per cell; a wrap drops the cell, otherwise
           a cell is appended to S' left of n (S' 0 1^n 0 ...). Then RING := ring(p - 1) and MV copies S' back to the
           right of n, adjacent to it (the gap g grows by the dropped count).
  FINAL    d = 1 (RING has no 1s): erase the marker; n' := n minus its first cell, RING' := S minus its first cell
           (two zeros between); FDIV divides n' by phi = |S|; if exact, CMP moves a hole through n' once per RING'
           cell: phi = n - 1 (n prime) -> next n; phi < n - 1 -> HALT.
  NEXT     n += 1; S := 1^n; marker; RING := ring(n), by one travelling hole over n.

    python problems/lehmer/hand_lehmer.py          # writes machines/lehmer_hand<N>.tm
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "src"))
from bb.nqltm import NqlMachine  # noqa: E402

L, R = "L", "R"
GADGET = """g0 1 R g1 1 R g1
g1 0 L SHRINK_END 1 R g2
g2 0 L PRIME_LEFT 1 R g3
g3 0 L PRIME_LEFT 0 L g4
g4 1 L SHRINK_END 1 L g5
g5 0 R g7 0 L g5
g6 0 L g8 0 L g7
g7 1 R g9 0 L g7
g8 0 R g9 0 L g8
g9 0 R g10 0 R g2
g10 1 R g10 0 R g11
g11 1 R g12 1 R g11
g12 0 L g14 0 L g13
g13 1 L g6 1 L g13
g14 0 L g15 1 L g14
g15 1 R g4 1 L g18
g18 1 R g19 1 L g18
g19 1 R g2 1 R g19"""


def build():
    M = {}

    def st(name, on0, on1):
        assert name not in M, name
        M[name] = (on0, on1)

    def scan(name, d, target, write=0, turn=None):
        """Over 1s in direction d; at the first 0 write `write`, move `turn` (default d), enter target."""
        st(name, (write, turn or d, target), (1, d, name))

    def skip(name, d, target, turn=None):
        """Over 0s in direction d; at the first 1 leave it, move `turn` (default d), enter target."""
        st(name, (0, d, name), (1, turn or d, target))

    def step(name, target, d, write=None):
        """One cell, then target; write fixed if given."""
        st(name, (0 if write is None else write, d, target), (1 if write is None else write, d, target))

    # ---------------------------------------------------------------- BOOT / NEXT
    # Boot writes the skeleton  1 0 0 1 0  (n = 1, S empty, sep1, marker, sep2, RING empty) so that NEXT's passes are uniform.
    st("BOOT", (1, R, "BT1"), (1, R, "BT1"))                # n = 1 at cell 0
    step("BT1", "BT2", R)                                   # n/S sep (0)
    step("BT2", "BT3", R)                                   # sep1 (0)
    step("BT3", "BT4", L, write=1)                          # marker at cell 3; back
    step("BT4", "BT5", L)                                   # cell 2
    step("BT5", "BT6", L)                                   # cell 1
    step("BT6", "NX_L", L)                                  # cell 0 (n); onto the blank at -1
    step("NX_L", "NX", R)                                   # onto n's first cell
    # travelling hole over n; per pass S += 1 (fill sep1; the marker becomes sep1, sep2 becomes the marker, RING[0] becomes sep2) and RING += 2 - 1.
    st("NX", (0, R, "NX_END"), (0, R, "NX_N"))              # hole; a 0 is the n/S separator: n exhausted
    scan("NX_N", R, "NX_S")                                 # rest of n; onto S's first cell
    scan("NX_S", R, "NX_M1", write=1)                       # over S; fill sep1; onto the marker
    step("NX_M1", "NX_M2", R, write=0)                      # marker := 0 (new sep1)
    step("NX_M2", "NX_M3", R, write=1)                      # sep2 := marker
    step("NX_M3", "NX_R", R, write=0)                       # RING[0] := sep2
    scan("NX_R", R, "NX_A", write=1)                        # over RING; append
    step("NX_A", "NX_B1", L, write=1)                       # append second; turn
    scan("NX_B1", L, "NX_B2")                               # back over RING to sep2
    step("NX_B2", "NX_B3", L)                               # sep2; onto the marker
    step("NX_B3", "NX_B4", L)                               # marker; onto sep1
    step("NX_B4", "NX_B5", L)                               # sep1; onto S's last cell
    scan("NX_B5", L, "NX_B6")                               # over S to the n/S sep
    step("NX_B6", "NX_B7", L)                               # onto n's last cell
    scan("NX_B7", L, "NX", write=1, turn=R)                 # over n to the hole; refill; advance
    # n exhausted: S = 1^n, marker, RING = 1^(n+1). Erase RING's last two cells -> ring(n).
    scan("NX_END", R, "NX_E2")                              # over S to sep1
    step("NX_E2", "NX_E3", R)                               # onto the marker
    step("NX_E3", "NX_E4", R)                               # onto sep2
    step("NX_E4", "NX_E5", R)                               # onto RING[0]
    scan("NX_E5", R, "NX_E6", turn=L)                       # over RING to the blank; back onto the last cell
    step("NX_E6", "NX_E7", L, write=0)                      # erase
    step("NX_E7", "TD0", L, write=0)                        # erase -> ring(n) in zero state; TD0 reads the cell to the left

    # ---------------------------------------------------------------- TD0: on the cell left of the pointer, moving L
    st("TD0", (0, L, "FIN"), (1, L, "TD_R"))                # 0: RING has no 1s (d = 1) -> FINAL
    scan("TD_R", L, "TD_M")                                 # over RING's 1s to sep2; onto the marker
    step("TD_M", "TD_Z", L)                                 # marker; onto sep1
    skip("TD_Z", L, "TD_S")                                 # zeros (sep1, gap) to S's last cell; continue L
    scan("TD_S", L, "TD_N")                                 # over S to the n/S sep; onto n's last cell
    scan("TD_N", L, "DIV", turn=R)                          # over n to the blank; onto n's first cell

    # ---------------------------------------------------------------- DIV
    st("DIV", (0, R, "DV_DONE"), (0, R, "DV_N"))            # hole; the n/S sep: n exhausted
    scan("DV_N", R, "DV_X")                                 # rest of n; onto S's first cell
    scan("DV_X", R, "DV_Z")                                 # over S; onto the first gap/sep1 zero
    skip("DV_Z", R, "DV_SEP2")                              # zeros to the marker; onto sep2
    step("DV_SEP2", "DV_INC", R)                            # onto RING[0]
    st("DV_INC", (1, R, "DV_LOOK"), (1, R, "DV_INC"))       # over 1s to the pointer; fill; look right
    st("DV_LOOK", (0, L, "DV_WRAP"), (0, L, "DV_RET"))      # 1: new pointer; blank: wrap
    scan("DV_WRAP", L, "DV_W0", turn=R)                     # back over RING to sep2; onto RING[0]
    step("DV_W0", "DV_W1", L, write=0)                      # RING[0] := pointer; onto sep2
    step("DV_W1", "DV_RM", L)                               # onto the marker
    scan("DV_RET", L, "DV_RM")                              # (no wrap) over RING's 1s to sep2; onto the marker
    step("DV_RM", "DV_RZ", L)                               # marker; onto sep1
    skip("DV_RZ", L, "DV_RS")                               # zeros to S's last cell; continue L
    scan("DV_RS", L, "DV_RN")                               # over S to the n/S sep; onto n's last cell
    scan("DV_RN", L, "DIV", write=1, turn=R)                # over n to the hole; refill; advance
    # n exhausted: read the pointer
    scan("DV_DONE", R, "DD_Z")                              # over S
    skip("DD_Z", R, "DD_SEP2")                              # zeros to the marker; onto sep2
    step("DD_SEP2", "DD_R", R)                              # onto RING[0]
    st("DD_R", (0, R, "DD_AFTER"), (1, R, "DD_R"))          # over 1s to the pointer; look right
    st("DD_AFTER", (0, L, "DD_DIVIDES"), (1, R, "DD_R2"))   # blank: pointer was last -> d | n
    scan("DD_R2", R, "SH_ERASE", turn=L)                    # to RING's end; back onto the last cell

    # ---------------------------------------------------------------- SHRINK: RING = 1^a 0 1^b -> ring(d-1)
    step("SH_ERASE", "SH_FILL", L, write=0)                 # erase last
    st("SH_FILL", (1, L, "SH_BACK"), (1, L, "SH_FILL"))     # left over 1s; fill the pointer; continue
    scan("SH_BACK", L, "SH_FWD", turn=R)                    # to sep2; onto RING[0]
    scan("SH_FWD", R, "SH_LAST", turn=L)                    # over RING to the blank; back
    step("SH_LAST", "TD0", L, write=0)                      # last := 0 -> ring(d-1)

    # ---------------------------------------------------------------- d | n: primality of d
    step("DD_DIVIDES", "PE_BACK", L, write=1)               # fill the pointer: RING = 1^d
    scan("PE_BACK", L, "g0", turn=R)                        # to sep2; onto RING[0]
    for line in GADGET.splitlines():
        n, w0, d0, t0, w1, d1, t1 = line.split()
        st(n, (int(w0), d0, t0), (int(w1), d1, t1))
    scan("SHRINK_END", R, "SE_LAST", turn=L)                # composite: to RING's end
    step("SE_LAST", "SH_LAST", L, write=0)                  # erase last; SH_LAST erases the new last -> ring(d-1)

    # ---------------------------------------------------------------- SIEVE at p (PRIME_LEFT on RING's last cell, RING = 1^p)
    step("PRIME_LEFT", "SV_GO", L, write=0)                 # pointer := last cell
    scan("SV_GO", L, "SV_GM")                               # over RING to sep2; onto the marker
    step("SV_GM", "SV_GZ", L)                               # marker; onto sep1
    skip("SV_GZ", L, "SV_GZ1", turn=R)                      # zeros to S's last cell; move R (onto the gap)
    step("SV_GZ1", "SV", L)                                 # back onto S's last cell
    # SV on S's last remaining cell (a 1): erase; look left: 1 -> more; 0 (n/S sep) -> it was the last
    step("SV", "SV_CHK", L, write=0)
    st("SV_CHK", (0, R, "SL_GO"), (1, R, "SV_R"))
    step("SV_R", "SV_Z", R)                                 # over the consumed cell; onto the gap
    skip("SV_Z", R, "SV_M2")                                # zeros (gap, sep1) to the marker; onto sep2
    step("SV_M2", "SV_INC", R)                              # onto RING[0]
    st("SV_INC", (1, R, "SV_LOOK"), (1, R, "SV_INC"))
    st("SV_LOOK", (0, L, "SV_WRAP"), (0, L, "SV_KEEP"))     # 1: keep the cell; blank: wrap -> drop
    scan("SV_WRAP", L, "SV_W0", turn=R)                     # back over RING to sep2; onto RING[0]
    step("SV_W0", "SV_W1", L, write=0)                      # RING[0] := pointer; onto sep2
    step("SV_W1", "SV_W2", L)                               # onto the marker
    step("SV_W2", "SV_W3", L)                               # onto sep1
    skip("SV_W3", L, "SV_W4", turn=R)                       # zeros to S's last cell; move R
    step("SV_W4", "SV", L)                                  # back onto it
    scan("SV_KEEP", L, "SV_K1")                             # keep: over RING to sep2; onto the marker
    step("SV_K1", "SV_K2", L)                               # marker; onto sep1
    skip("SV_K2", L, "SV_K3")                               # zeros to S's last cell; continue L
    scan("SV_K3", L, "SV_K4")                               # over S to the n/S sep; onto n's last cell
    scan("SV_K4", L, "SV_K5")                               # over n to the S'/n sep (or the blank); onto S''s last cell (or blank)
    scan("SV_K5", L, "SV_K6", write=1, turn=R)              # over S' to the blank; append; turn
    scan("SV_K6", R, "SV_K7")                               # over S' to the S'/n sep; onto n's first cell
    scan("SV_K7", R, "SV_K8")                               # over n to the n/S sep; onto S's first cell
    st("SV_K8", (0, L, "SV"), (1, R, "SV_K8"))              # over S's 1s; at the gap's first 0 step back onto S's last cell
    # last cell consumed: SL_GO on the consumed cell (0); advance the pointer once more, then normalize RING and MV
    step("SL_GO", "SL_Z", R)
    skip("SL_Z", R, "SL_M2")                                # zeros to the marker; onto sep2
    step("SL_M2", "SL_INC", R)
    st("SL_INC", (1, R, "SL_LOOK"), (1, R, "SL_INC"))
    st("SL_LOOK", (0, L, "SL_WRAP"), (0, L, "SL_KEEP"))
    scan("SL_WRAP", L, "SL_W0", turn=R)                     # drop: back to RING[0]
    step("SL_W0", "RN_END", R, write=1)                     # RING[0] stays 1: RING full; normalize
    scan("SL_KEEP", L, "SL_K1")                             # keep: to sep2; onto the marker
    step("SL_K1", "SL_K2", L)                               # onto sep1
    skip("SL_K2", L, "SL_K4")                               # zeros (sep1, the whole old S, n/S sep) to n's last cell; continue L
    scan("SL_K4", L, "SL_K5")                               # over n; onto S''s last cell (or blank)
    scan("SL_K5", L, "SL_K6", write=1, turn=R)              # over S'; append; turn
    scan("SL_K6", R, "SL_K7")                               # over S' to the sep; onto n
    scan("SL_K7", R, "SL_KZ")                               # over n to the n/S sep
    skip("SL_KZ", R, "SL_KM")                               # zeros to the marker; onto sep2
    step("SL_KM", "SL_FILL", R)                             # onto RING[0]
    st("SL_FILL", (1, R, "RN_END"), (1, R, "SL_FILL"))      # fill the pointer (index >= 1 after a keep)
    scan("RN_END", R, "RN_LAST", turn=L)                    # RING full: to its end
    step("RN_LAST", "RN_LAST2", L, write=0)
    step("RN_LAST2", "MV_GO", L, write=0)                   # ring(p-1) zero state; on the cell left: RING's last 1 (p >= 3) or sep2 (p = 2)

    # ---------------------------------------------------------------- MV: S' 0 1^n 0 0^k 0 1 0 RING -> 1^n 0 1^phi 0^(k-phi) 0 1 0 RING
    st("MV_GO", (0, L, "MV_Z"), (1, L, "MV_R"))             # 1: RING's last 1 (p >= 3), now moving L inside RING; 0: sep2 (p = 2), now on the marker
    scan("MV_R", L, "MV_M")                                 # over RING's 1s to sep2; onto the marker
    step("MV_M", "MV_Z", L)                                 # marker; onto sep1
    skip("MV_Z", L, "MV_N")                                 # zeros (sep1, gap) to n's last cell; continue L
    scan("MV_N", L, "MV_SP")                                # over n to the S'/n sep; onto S''s last cell
    scan("MV_SP", L, "MV", turn=R)                          # over S' to the blank; onto S''s first cell
    st("MV", (0, R, "MV_DONE"), (0, R, "MV_S"))             # consume S''s first cell; 0 = S' empty (we're on the S'/n sep)
    scan("MV_S", R, "MV_N2")                                # over S''s rest to the S'/n sep; onto n's first cell
    scan("MV_N2", R, "MV_APP")                              # over n to the n/S sep; onto the first gap cell
    scan("MV_APP", R, "MV_BACK", write=1, turn=L)           # over the new S's 1s; append at the first 0; turn
    scan("MV_BACK", L, "MV_B2")                             # back over the new S to the n/S sep; onto n's last cell
    scan("MV_B2", L, "MV_B3")                               # over n to the S'/n sep; onto the consumed region
    skip("MV_B3", L, "MV_B4")                               # zeros to S''s last remaining 1; continue L
    scan("MV_B4", L, "MV", turn=R)                          # over S' to the blank; onto S''s first cell
    # (MV_GO for p = 2: RING is empty, MV_GO read sep2 = 0 and moved L onto the marker; MV_Z must first pass the marker:)
    M["MV_GO"] = ((0, L, "MV_GO2"), (1, L, "MV_R"))
    step("MV_GO2", "MV_Z", L)                               # (p = 2) marker; onto sep1
    # done: MV read the S'/n sep and moved R onto n's first cell. Go to TD0's job: is d = 1? Walk to RING: over n, sep, S, zeros, marker, sep2, RING[0]...
    scan("MV_DONE", R, "MD_S")                              # over n to the n/S sep; onto S's first cell
    scan("MD_S", R, "MD_Z")                                 # over S; onto the gap
    skip("MD_Z", R, "MD_SEP2")                              # zeros to the marker; onto sep2
    step("MD_SEP2", "TD0", R)                               # onto RING[0]; TD0 reads it: 1 -> d >= 2 (TD_R scans L: fine, it's on RING[0]... TD_R moves L over 1s: RING[0] is 1 and TD0 moved L onto sep2 -> TD_R reads 0 at once: ok); 0 -> ring(1): FINAL

    # ---------------------------------------------------------------- FINAL (TD0 read 0 at RING[0]'s place / left of the pointer, moving L)
    # From TD0: for ring(1) RING = "0"; TD0 is on sep2 (from SH_LAST/NX_E7: the cell left of the last cell) or... via MD_SEP2 TD0 is ON RING[0] = 0 and moves L onto sep2. Via SH_LAST/SE_LAST/NX_E7: TD0 is on the cell left of the pointer = sep2 for ring(1), moves L onto the marker. Two different positions! Normalize: FIN skips zeros L to the marker (from sep2: one zero; from the marker: none... FIN would read the marker 1 immediately).
    skip("FIN", L, "FIN_M", turn=L)                         # zeros to the marker; erase it? we're on it: (1, L): write... skip leaves the 1. Redo:
    M["FIN"] = ((0, L, "FIN"), (0, L, "FIN_Z"))             # zeros L to the marker; erase it; onto sep1
    skip("FIN_Z", L, "FIN_S")                               # zeros (sep1, gap) to S's last cell; continue L
    scan("FIN_S", L, "FIN_N")                               # over S to the n/S sep; onto n's last cell
    scan("FIN_N", L, "FIN_E1", turn=R)                      # over n to the blank; onto n's first cell
    step("FIN_E1", "FIN_E2", R, write=0)                    # erase n's first cell: n' = 1^(n-1)
    scan("FIN_E2", R, "FIN_E3")                             # over n' to the n/S sep; onto S's first cell
    step("FIN_E3", "FIN_E4", L, write=0)                    # erase it: two zeros before RING' = S's rest; onto the sep
    step("FIN_E4", "FIN_E5", L)                             # onto n''s last cell
    scan("FIN_E5", L, "FDIV", turn=R)                       # over n' to the blank; onto n''s first cell
    # FDIV: hole through n'; RING' = 1^(phi-1) 0^... after two zeros; pointer = the first 0 after RING''s 1s (zero state)
    st("FDIV", (0, R, "FD_DONE"), (0, R, "FD_N"))
    scan("FD_N", R, "FD_S")                                 # over n' to the first zero; onto the second
    step("FD_S", "FD_INC", R)                               # onto RING'[0]
    st("FD_INC", (1, R, "FD_LOOK"), (1, R, "FD_INC"))
    st("FD_LOOK", (0, L, "FD_WRAP"), (0, L, "FD_RET"))
    scan("FD_WRAP", L, "FD_W0", turn=R)                     # back over RING' to the second zero; onto RING'[0]
    step("FD_W0", "FD_W1", L, write=0)                      # RING'[0] := pointer; onto the second zero
    step("FD_W1", "FD_RS", L)                               # onto the first zero
    scan("FD_RET", L, "FD_RS")                              # over RING' to the second zero; onto the first
    step("FD_RS", "FD_RN", L)                               # onto n''s last cell
    scan("FD_RN", L, "FDIV", write=1, turn=R)               # over n' to the hole; refill; advance
    step("FD_DONE", "FD_R", R)                              # (on the first zero after n') onto RING'[0]... FDIV read the first zero and moved R onto the second; FD_DONE steps onto RING'[0]
    st("FD_R", (0, R, "FD_AFTER"), (1, R, "FD_R"))
    st("FD_AFTER", (0, L, "CMP_FILL"), (1, R, "FD_NOT"))    # blank -> phi | n-1; else not
    scan("FD_NOT", R, "FD_ER", turn=L)                      # to RING''s end; back onto the last cell
    st("FD_ER", (0, L, "FD_Z1"), (0, L, "FD_ER"))           # erase 1s; a 0 -> Z1
    st("FD_Z1", (0, L, "FD_Z2"), (0, L, "FD_ER"))           # second 0 -> Z2; a 1: erase, back to ER
    st("FD_Z2", (0, L, "FD_Z2"), (1, L, "NX_REST"))         # zeros; n''s last cell -> restore n
    scan("NX_REST", L, "NX_INC", write=1, turn=L)           # over n' to cell 0: write 1; onto -1
    step("NX_INC", "NX_L", L, write=1)                      # n += 1; onto the blank at -2
    # phi | n - 1: compare phi with n - 1.  CMP_FILL on RING''s pointer: fill -> 1^phi.
    step("CMP_FILL", "CMP_TO_N", L, write=1)
    scan("CMP_TO_N", L, "CMP_TO_N2")                        # over RING' to the second zero; onto the first
    step("CMP_TO_N2", "CMP_H0", L)                          # onto n''s last cell
    step("CMP_H0", "CMP_R", R, write=0)                     # erase it (the hole); go right
    skip("CMP_R", R, "CMP_R1")                              # zeros to RING''s first remaining 1; continue R
    st("CMP_R1", (0, L, "CMP_SENT"), (1, L, "CMP_ERASE"))   # next cell: 0 -> that 1 is the sentinel; 1 -> erase the passed cell
    step("CMP_ERASE", "CMP_L", L, write=0)
    skip("CMP_L", L, "CMP_L1")                              # zeros to n''s rightmost 1; continue L
    scan("CMP_L1", L, "CMP_H", write=1, turn=L)             # over n' to the hole; refill; onto the cell left of it
    step("CMP_H", "CMP_R", R, write=0)                      # new hole; go right
    skip("CMP_SENT", L, "CMP_S1")                           # zeros to n''s rightmost 1; continue L
    scan("CMP_S1", L, "CMP_S2", write=1, turn=L)            # to the hole; refill; onto the cell left of it
    st("CMP_S2", (0, R, "PN_N"), (1, R, None))              # cell 0 (erased first cell): 0 -> the hole was at n''s first cell -> phi = n-1 -> prime; 1 -> HALT
    scan("PN_N", R, "PN_Z")                                 # over n' to the first zero
    st("PN_Z", (0, R, "PN_Z"), (0, L, "PN_BACK"))           # zeros to the sentinel; erase it; back
    skip("PN_BACK", L, "PN_N2")                             # zeros to n''s last cell; continue L
    scan("PN_N2", L, "PN_REST", write=1, turn=L)            # over n' to cell 0: write 1 (n restored); onto -1
    step("PN_REST", "NX_L", L, write=1)                     # n += 1; onto -2
    return M


def to_nql(M, start="BOOT"):
    names = [start] + [n for n in M if n != start]
    idx = {n: i for i, n in enumerate(names)}
    table = []
    for n in names:
        row = []
        for w, d, t in M[n]:
            assert t is None or t in idx, (n, t)
            row += [w, 1 if d == "R" else -1, -1 if t is None else idx[t]]
        table.append(tuple(row))
    return NqlMachine(names, table)


def write_tm(m, path):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        for name, r in zip(m.names, m.table):
            f.write(f"{name} = {r[0]} {'R' if r[1] == 1 else 'L'} {'HALT' if r[2] == -1 else m.names[r[2]]} {r[3]} {'R' if r[4] == 1 else 'L'} {'HALT' if r[5] == -1 else m.names[r[5]]}\n")


if __name__ == "__main__":
    M = build()
    m = to_nql(M)
    out = HERE / "machines" / f"lehmer_hand{m.states}.tm"
    write_tm(m, out)
    print(f"wrote {out}: {m.states} states")
