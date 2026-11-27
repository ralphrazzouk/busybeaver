"""Reproduce the 42-state search for Goldbach's other conjecture, refined: halt at the third odd n >= 3 that is not p + 2a^2.

Goldbach's other conjecture (every odd composite is a prime plus twice a square) fails at 5777 and 5993 (Stern 1856); whether these are the only exceptions is open. With a >= 0 the primes are representable too, so the exceptions among odd n >= 3 are exactly the non-representable n, and the machine halts iff there are at least three of them.

Tape: 1^c 0 1^p 0 1^m 0 1^k with n = p + m, m = 2a^2, k = 2a + 1 and c failures so far, growing leftward two cells left of p. The 18-state primality gadget of the 25-state Goldbach machine (anonymous 2016, reduced and verified by Leng) tests p in place. Prime: R1-R7 fill both separators (n + 2 cells), rewrite k as 1 and erase the rest of k, tolerating one travelling hole; B1 and W1-W3 walk back to p. Composite: C1, C2 open a travelling hole at k's first cell; for each cell of k, P1, P2 walk to the p|m separator, S1, S2 look two cells left, and S3, S4 move the separator left by two (p -= 2, m += 2); Q1-Q3 return to the hole and advance it; at k's end Q3, Q4 append two cells (k += 2) and W1-W3 return to p. Exhaustion: when S2 finds p's left boundary (p = 1), K1, K2 append a counter cell and RET re-enters the prime path for n + 2; with two cells already present, K2/1 is undefined and the machine halts. Three half-read pairs share states (S4/C3, Q4/S1, g9/S3), and g0/0 is the boot: 16 steps from the blank tape to the clean entry for n = 3.

    python problems/goldbach_other/hand_goldbach_other42.py     # writes machines/goldbach_other_hand42.tm
"""
from pathlib import Path

TABLE = """g0 = 1 R R1 1 R g1
g1 = 0 L C1 1 R g2
g2 = 0 L R1 1 R g3
g3 = 0 L R1 0 L g4
g4 = 1 L C1 1 L g5
g5 = 0 R g7 0 L g5
g6 = 0 L g8 0 L g7
g7 = 1 R g9 0 L g7
g8 = 0 R g9 0 L g8
g9 = 0 R g10 1 R S4
g10 = 1 R g10 0 R g11
g11 = 1 R g12 1 R g11
g12 = 0 L g14 0 L g13
g13 = 1 L g6 1 L g13
g14 = 0 L g15 1 L g14
g15 = 1 R g4 1 L g18
g18 = 1 R g19 1 L g18
g19 = 1 R g2 1 R g19
R1 = 1 R R2 1 R R1
R2 = 1 R R3 1 R R2
R3 = 0 R R4 0 R R4
R4 = 0 R R5 0 R R5
R5 = 1 R R6 1 R R6
R6 = 0 R R7 0 R R6
R7 = 0 L B1 0 R R7
B1 = 0 L B1 1 L W1
C1 = 0 R C2 1 R C1
C2 = 0 R S4 1 R C2
P1 = 0 L P2 1 L P1
P2 = 0 L Q4 1 L P2
S2 = 0 L K1 0 R g9
S4 = 1 R Q1 0 L P1
Q1 = 0 R Q2 1 R Q1
Q2 = 1 R Q3 1 R Q2
Q3 = 1 R Q4 0 L P1
Q4 = 1 L W1 1 L S2
W1 = 0 L W2 1 L W1
W2 = 0 L W3 1 L W2
W3 = 0 R g0 1 L W3
K1 = 1 R RET 1 L K2
K2 = 1 R RET 0 R HALT
RET = 0 R R1 1 R RET
"""


def build() -> str:
    names = [line.split()[0] for line in TABLE.splitlines()]
    if len(names) != 42 or len(set(names)) != 42:
        raise ValueError("expected 42 distinct states")
    return TABLE


if __name__ == "__main__":
    target = Path(__file__).resolve().parent / "machines" / "goldbach_other_hand42.tm"
    target.write_text(build(), encoding="utf-8")
    print(f"wrote {target}")
