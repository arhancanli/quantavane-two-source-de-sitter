Programs for "The large-multipole test is exact for static Lovelock black holes with non-positive cosmological constant"
(Arhan Canli, Quantavane), version 1.0

Python 3.9 or newer. Program 4 needs numpy, the others need no packages. Run everything inside this folder.
Each program needs about a second or less on one core of a laptop. The last line is RESULT ALL CHECKS PASSED; a check that does
not pass stops the program with an error.
./run_and_check.sh python3 PROGRAM runs a program and fails unless this line is there.
Each program contains controls: changed statements that must be rejected.

1. check_identity.py          Theorem 2. The potential (6.19) of Takahashi and Soda, typed as printed; random polynomials W of degree 1 to 5,
                              n = 2 to 11, K = 1, 0, -1, both signs of mu. Exact fractions. Optional arguments: seed, number of backgrounds.
2. check_symbolic.py          Equation (14) as a polynomial identity in eight letters, and the polynomials behind equation (18).
3. check_einstein.py          Einstein gravity: the potential becomes the one of Kodama and Ishibashi, and Corollary 4. Exact fractions.
4. check_field_equations.py   The scalar and tensor master equations, put into the linearised field equations of Einstein-Gauss-Bonnet
                              gravity computed from the full metric. D = 5 and 6. Exact arithmetic modulo a prime.
5. check_boundary.py          Lemmas 2 and 3: smooth components at the future horizon, limits at infinity for cubic W. Exact fractions.
6. check_thresholds.py        Equation (4) for general Lovelock theories, equation (18), Corollary 3 against a scan of the two convexity
                              conditions, and the comparison with printed thresholds. Parts 1 and 2 exact, the rest floating point.
7. check_modes.py             Floating point, an illustration only: the number of growing modes just inside and outside the threshold.

What a program proves and what it does not: an identity checked at sample points is a test of the proof on paper, not a proof.
Program 2 is a complete check of equation (14).
