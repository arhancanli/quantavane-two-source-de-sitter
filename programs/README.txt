Programs for "Photon orbits, surface gravities and linear strong cosmic censorship for rotating de Sitter black holes".

Python 3.9 or newer. The two exact programs need nothing else; the two numerical ones need mpmath (tested with 1.4.1).
Each program prints its checks, contains wrong statements that it must reject (controls), and ends with one line
"RESULT ALL CHECKS PASSED". Each needs about one to two seconds. run_and_check.sh is used by the workflow.

photon_orbit_exact.py     The identities in the proof of Theorem 1, the angular identity (20) and the condition behind (22), as identities
                          between polynomials with rational coefficients. Three controls.
odd_dimensions_exact.py   Theorem 5(a), exact. (1) The rational identities behind (32), (33) and (37) at 360 rational points, n = 1..9.
                          (2) The certificate: all coefficients of the polynomial that gives (35) are positive, for n = 2, for n = 3 and
                          for all n >= 4 at once (48 coefficients). The proof of Theorem 5(a) depends on part (2). Two controls.
photon_orbit_numeric.py   Independent numerical test, 50 digits. It does not use the formulas of the paper: the orbits come from the angular
                          velocity of null directions, lambda from a second derivative, the surface gravities from the norm of a Killing field.
                          22 Kerr-de Sitter and 34 Myers-Perry-de Sitter black holes (D = 5, 7, 11, 19), and inequality (38) on a grid.
                          lambda < kappa_+ for D >= 7 and (38) for n >= 2 are numerical evidence, not theorems. One control.
modes.py [m1,m2,...]      Quasinormal modes from power series and Newton's method, default m = 2,4, compared with (4) and (6), and the
                          coefficient of the non-smooth part at the Cauchy horizon. Illustration only. One control.
poly.py                   Exact polynomials, used by the two exact programs.
