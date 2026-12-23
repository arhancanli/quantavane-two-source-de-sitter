Programs for "An area bound for horizons in static and rotating spacetimes with a positive cosmological constant"
(Arhan Canli, Quantavane), version 1.0
https://github.com/arhancanli/quantavane-horizon-area-bound

Python 3.9 or newer with numpy; kerr_de_sitter.py also needs mpmath (python3 -m pip install numpy mpmath). Run them inside this folder.
The last line is RESULT ALL CHECKS PASSED, or the number of failed checks and an exit code different from zero.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Each program contains controls: wrong formulas, wrong bounds or wrong parameters that it has to reject.

1. python3 identity.py
   Exact rational arithmetic with truncated power series: the pointwise identity (4) with the source term for u with tr P not zero,
   on random 3-metrics, and Lemma 1 on random 4-metrics with the (t,phi) symmetry. Floating point: identity (3), with the source term,
   on a slice [0,pi] x S^2 without spherical symmetry. Controls: no term with S; opposite sign of e(w)^2.

2. python3 kerr_de_sitter.py
   Lemma 1 on four slices by finite differences with 40 digits, and the lowest eigenvalues of -Lap - Ric(nu,nu) on both horizons.
   Controls: opposite sign of e(w)^2; two sets of parameters without a black hole; the round sphere with eigenvalues -2, 0, 4.

3. python3 families.py
   The bounds of Theorem 1, the bound with charge and the bound (7) on random black holes; the index of the horizons from closed
   formulas. Control: a wrong bound; parameters without a black hole.

4. python3 matter_spheres.py
   Identity (3) on four spherical slices with a black hole horizon, a cosmological horizon and matter, by a Chebyshev method.
   Control: no term with S.

Programs 1, 2 and 4 share no code. Programs 2 to 4 and part C of program 1 use floating point arithmetic. They are tests and not proofs.
