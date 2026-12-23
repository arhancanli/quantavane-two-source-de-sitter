Programs for "Maximal supergravity in five dimensions: non-zero vacuum energy only for five gauge algebras".
Python 3.12, numpy, python-flint 0.9.0 (exact polynomials over the rational numbers).  Each program ends with one line "RESULT ALL CHECKS PASSED".
run_and_check.sh COMMAND runs a command and accepts it only if this line is there and the word FAILED does not occur.

e6.py                  E6 on the 27 from the cubic form of three 3x3 matrices; the sl2-invariant part of the 351; exact linear algebra
foundations.py         general facts: projection on e6, X[v] = -(3/2) P(R_v), tr h^4, the sl(4) tensor and its rigidity
potential.py           the coefficient 5 in the potential
solvable.py            facts used for solvable gauge algebras
sl2_classes.py         the list of nine classes
classes_complete.py    complete solution of the quadratic constraint, class by class (arguments: names of classes)
second_solver.py       second program, separate code, another basis of the 27: all solution families of the nine classes, tested at random points;
                       a family without points has to be proved empty (1 = 0 derived exactly); the list of normal forms of l is compared with
                       the multiplets of l that the program computes (for A2 one of the two triplets, an element of E6 exchanges them)
controls.py            changed inputs that have to be rejected, among them two mistakes of earlier versions
sector_exact.py        version 1.1, section on the SU(3,1) theory: the group Gamma and its fixed scalars, the closed form of V, the identities of the
                       uniqueness proof; exact.  (An optional number as argument uses only a part of the nodes; without argument the check is complete.)
sector_second.py       separate code and another basis of the 27: the closed form from the definition of V modulo a prime; masses at the vacuum
