Programs for "Scalar-type mode stability of static vacuum black holes with a cosmological constant in every dimension"
(Arhan Canli, Quantavane), version 1.0

Python 3.9 or newer, no other packages. All tests use exact rational numbers. Run everything inside this folder.
Each program needs a few seconds or less on one core of a laptop. The last line is RESULT ALL CHECKS PASSED; a check that does
not pass stops the program with an error.
./run_and_check.sh python3 PROGRAM runs a program and fails unless this line is there.
Each program contains controls: changed statements that must be rejected.

1. check_einstein.py      Section 2.2, equation (9). The metric perturbation built from a solution u solves the linearised Einstein
                          equations. The Ricci tensor is computed from the full metric. n = 2 to 10, K = 1, 0, -1, one growing and one
                          static mode in each case. Optional arguments: seed, largest n.
2. check_identities.py    Sections 4 and 5 and equation (5). Identities between polynomials with all parameters as symbols, and the
                          polynomial inequalities for (i), for (ii) with K = 1 and 0, and for one case of K = -1. The two other cases
                          of K = -1 are done by hand in the paper; program 3 tests them.
3. check_direct.py        Proposition 4. The printed potential V_S and the closed form of S; the sign of V_S + f S' - S^2 at random and
                          extreme rational points, n = 2 to 12. Shares no code with programs 1 and 2. Optional arguments: seed, loops.
4. check_boundary.py      Equations (10) to (13) and Lemma 2 (inversion), and the limit 2(n-1) used in Section 6.
5. check_charged_flat.py  Section 9. The printed potential V_S- of the charged hole, equation (18), the sign of C, and C = 0 at
                          extremality. n = 2 to 13. Optional argument: seed.
6. check_instability.py   Section 8. Products S^p x S^q with a rational hole for which the integrand of J is negative everywhere.
7. check_static.py        Lemma 3 (the trace and the r i equation) and Newton's equation in Section 7.

What a program proves and what it does not: an identity checked at sample points is a test of the proof on paper, not a proof.
The symbolic identities in program 2 are complete checks of these identities.
