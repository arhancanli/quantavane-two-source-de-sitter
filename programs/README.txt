Programs for "Scalar-type gravitational modes of charged static black holes with a cosmological constant"
(Arhan Canli, Quantavane), version 2.0

Python 3.9 or newer; programs 3, 7 and 8 and the two extra programs need numpy. Run everything inside this folder. The last line of
each program is RESULT ALL CHECKS PASSED. ./run_and_check.sh COMMAND runs a program and stops with an error unless exactly this line
is there. Each program contains controls: changed statements that must be rejected.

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
4. check_growth.py            Floating point: the numbers of Section 13. Argument "rates" or "threshold".

New in version 2.0:
5. check_order.py             Exact rational numbers, no numpy, under a second. Lemma 7 at random points for n = 2 to 13; positive Bernstein
                              coefficients for Theorem 6 (D = 7, l = 3) and Theorem 8(a); the reductions of Section 10 against the original
                              formula at random points. The signs of these polynomials are used in the proofs.
6. check_charge.py            Exact rational numbers, no numpy, written separately: the steps of the proof of Theorem 7, Theorem 10, the algebra
                              of Theorem 9.
7. strip_d6.py                Interval arithmetic: Theorem 8(d), three unstable non-extremal holes in D = 6.
8. critical_charge.py         Interval arithmetic: rigorous enclosures of the critical charge at fixed r_h/r_c.
                              Arguments: D, list of r_h/r_c, number of cells. Example: python3 critical_charge.py 7 0.5,0.7 16000
                              It ends with an error (exit code 1) if any requested enclosure is not certified.

Extra, not used in the paper:
   certify_boxes.py           Interval certificate of the threshold of Theorem 5 on a whole range of A, with one file of all boxes.
                              Example: python3 certify_boxes.py 5 2 480 12000. It prints exactly which ranges of A are certified and ends
                              with an error if any box stays open. For l >= 3 it lists ranges where the extremal end grows although no
                              threshold was seen; it never reads "no threshold seen" as "no growth".
   random_holes.py            Floating point: the static equation at random holes against Theorems 6, 8 and 9. Argument: number of holes.
Used by these: intervals.py (outward rounding), static_mode.py (static equation, floating point), search.py (choice of parameters, proves
nothing). Rounding: every elementary operation is rounded outwards with nextafter; exp, expm1, log, log1p of numpy are ASSUMED accurate
to 1e-14 relative (tested at 2000 points, not proved), sin and cos to 1e-11 of the angle in program 7.

An identity checked at sample points is a test of the proof on paper, not a proof. Programs 2 and 4 are numerical and prove nothing.
