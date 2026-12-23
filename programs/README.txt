Programs for "Black holes of quadratic gravity at every horizon radius but one, and the absence of particle-like vacuum solutions"
(Arhan Canli, Quantavane), version 1.0

Python 3.9 or newer, no other packages. Run everything inside this folder. Each program needs about one second or less.
The last line is RESULT ALL CHECKS PASSED, or the number of checks that did not pass and an exit code different from zero.
./run_and_check.sh python3 PROGRAM runs a program and fails unless this line is there and every check passed.
Equation and lemma numbers are those of the paper.

1. threshold.py         The bounds (18) for mu* = (p*)^2. Exact rational arithmetic with polynomials in 1/x. The small trial tensor gives the bounds
                        of Theorem 2 (i), which can also be checked by hand; the two long ones give 0.876154 < p* < 0.876163 (remark in Section 5).
                        This is a statement about the linear problem on Schwarzschild. It uses that there is only one mode (Lemma 9).
                        Controls: curvature with the wrong sign, another trial tensor.
2. threshold_second.py  The same, second method: the operator is built from the frame rotation and the sectional curvatures, and the integrals are
                        computed by quadrature in floating point. Also formula (17), and a random test of Lemma 9 (a). Controls as above.
3. identities.py        Exact check on random solutions (Taylor series with rational coefficients): equations (4) to (12), the Ricci tensor (5) from the
                        usual formulas, Lemma 3 (a), the equation of v in Lemma 7, and that solutions of (14) satisfy div rho = 0, L rho = mu rho.
                        Controls: Q changed by one percent of xi, a changed linear system.
4. shooting.py          Floating point. Solutions from the horizon outwards: how they leave the regions of Section 4, the values in the table of
                        Section 7, the threshold, and the value at m r_h = 1 published in arXiv:2609.21797. Control: a wrong factor in equation (3).

What a program proves and what it does not: program 1 is a proof of the sharper bounds, given Lemma 9 and (18). Programs 2 and 4 are numerical tests.
Program 3 tests identities at random points; the paper proves them by calculation. The theorems do not depend on any program.
