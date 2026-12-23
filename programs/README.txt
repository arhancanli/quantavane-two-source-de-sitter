Programs for "Scalar-type gravitational modes of charged static black holes with a cosmological constant"
(Arhan Canli, Quantavane), version 1.0

Python 3.9 or newer; only program 3 needs a further package (numpy). Run everything inside this folder. The last line of each program is
RESULT ALL CHECKS PASSED. ./run_and_check.sh COMMAND runs a program and fails unless exactly this line is there.
Each program contains controls: changed statements that must be rejected.

1. check_identities.py        Exact rational numbers. Lemma 4 from the potentials as printed by Kodama and Ishibashi, both fields, n = 2 to 15; the
                              identity (8) at a horizon; all identities and polynomial inequalities of Sections 5 to 7; the inequalities of
                              Section 6 for each n from 6 to 399; the ends of the interval in Theorem 3 in Q(sqrt 10). Optional argument: seed.
2. check_static.py            Floating point, separate code: only f and the static equation are used, no deformation and no trial function.
                              Counts the zeros of the static solution that is regular at the event horizon. "small": 302 holes, about a second.
                              "full 600 0.06" and "full 1200 0.03": 2565 holes at two step sizes, some minutes.
                              Limits: only the field Phi_-; where the near-horizon bound is violated the program does not count zeros but
                              reads the oscillation off the near-horizon formula.
3. check_einstein_maxwell.py  Linearised Einstein-Maxwell equations from the full metric, modulo a prime, with random n, K, lambda, M, Q, k^2,
                              sigma: the master equations with both printed potentials, equations (5) to (7), the boundary potential.
                              Arguments: seed, and "general" or "l1" (the case m = 0). Needs numpy.
4. check_growth.py            Floating point: the numbers of Section 9. Argument "rates" or "threshold".

An identity checked at sample points is a test of the proof on paper, not a proof. Program 4 is numerical and proves nothing.
