Programs for the theorem on one set of O6-planes without symmetry (Section "O6-planes without symmetry" of the paper)
Arhan Canli, Quantavane, 2026. MIT licence. Python 3 with numpy and python-flint: pip install -r requirements.txt

Files
  check_identities.py   exact check, at random rational points and from the ten-dimensional equations, of every formula of the section: the identity for one axis,
                        the trace relations, the weighted sum in the letters x, m, l, y, and the formulas of the lemma on the two corners. Standard library only.
  prove1.py             first program: the sign conditions of the certificate. Integer polynomials; Bernstein coefficients in floating point with a bound for the rounding error.
  prove2.py             second program: the same conditions. Formulas and arithmetic written separately; the loop over the boxes and the command line follow the plan of prove1.py. Other starting formulas; rational functions; exact integer Bernstein coefficients.

Regions (eps = sign of P12 P23 P31, S = x1+x2+x3, e = S/(1+eps S))
  P    eps = 1, all x_i > 0
  M1   eps = 1, x1 < 0 < x2, x3, 1+S < 0, e >= 3          M2   the same with e <= 3
  N    eps = -1, all x_i > 0, S < 1

Conditions, with their names in the paper
  L2     (L)   the part of the trilinear form E1 with one diagonal letter
  K      (K)   the quadratic form of the row i against lambda_i e F_i, at the nodes a (t < 10/9), b (t = 10/9), c (t = 1.6547), d (t = 10/3)
  kap    (R)   the product term, times theta_i, against K0. The number called theta_i in the programs is varpi_i in the paper
  half   (J)   the rest of the product term, if theta_i < 1
  mix, same    the two inequalities for k_1, k_2, k_3 with square roots, each with several alternatives
  H row        the matrices T_a, regions M1 and M2 only
  fbar         the scalar inequality for the 15 pairs (K0, N)

Commands. Every program ends with a line "LAST ... ALL=True" and exit code 0, or "ALL=False" and exit code 1; a time limit counts as not proved.
  python check_identities.py                      RESULT ok 129 bad 0
  python prove1.py P fbar                         ... scalar inequality for 1 pairs: PROVED  ALL=True      (the pair of region P; M1 fbar: all 15 pairs)
  python prove1.py all prove                      LAST all ... ALL=True
  python prove2.py P fbar                         ... scalar inequality PROVED  ALL=True                   (all 15 pairs)
  python prove2.py P prove                        ... PROVED  ALL=True       (also M1, M2, N)
  python prove2.py N match                        ... exact comparison with the letters of the paper: True  ALL=True       (also P, M1, M2)
  --part A/B splits a region into B parts, all of which are needed; --cut D cuts every ordering D times first.

Controls
  --control 1 to 5 change one constant (see the head of prove1.py); with --expect-fail the exit code is 0 only if the program then does not prove the conditions.
  --near z0,z1,z2,z3 follows only the boxes around one point. This proves nothing for a region and is used to test the controls in M1, M2 and N.
  At the same points the unchanged programs succeed; the workflow tests both.
  The weaker bound --control 4 (condition half) is tested in M1 and N, with prove1.py. A factor 0.5 instead of 0.1 is not detected there.

The workflow .github/workflows/one_set_o6.yml runs all of this on public machines, in jobs of less than one hour. Its job "all together" succeeds only if every part of every
region is proved by both programs, every control fails as it must, and the identities and the comparison agree.
