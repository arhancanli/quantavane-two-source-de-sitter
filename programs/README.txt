Programs for "Instantaneously geometric modular flow of a free scalar field on a spacelike slice needs an umbilic edge in
dimension D >= 4" (Arhan Canli, Quantavane), version 1.0
https://github.com/arhancanli/quantavane-modular-flow-edge

Python 3.9 or newer with sympy (1, 2), numpy (3, 4) and scipy (4): python3 -m pip install numpy scipy sympy
Run them inside this folder. Each needs a few seconds. The last line is RESULT ALL CHECKS PASSED, or the number of failed checks
and an exit code different from zero. ./run_and_check.sh COMMAND runs a program and fails unless this line is in the output.

1. python3 check_symbols.py     exact
   Lemma 9: the symbols of order 0 and -1 of the operator Omega (homogeneous slices, n = 3), the change by the term Q phi pi, and an
   independent first-order kernel for a static flow on a flat slice. The curvature of the frozen metric at the edge for D = 4 with
   free second fundamental form, lapse, shift and surface gravity. Controls: two wrong statements.

2. python3 check_edge.py        exact
   Section 5: the pair part of a quadratic lapse is a multiplier, the solution of M(k) = 0 for all k, the round ball, the coupling
   zeta, and the exact boost on a bent slice. Controls: the identity without the gradient term; the ball with the minimal tensor.

3. python3 ball_waves.py        floating point; a test, not a proof
   Unit ball in D = 4: l^2 h_l for the partial waves l = 4 ... 256. A non-zero limit means a logarithmic divergence.
   Controls: conformal term (0), conformal term and a mass (tends to 0), no change of the flow (0), three grids.

4. python3 edge_response.py     floating point; a test, not a proof
   The limit problem at the edge for D = 4 with general second fundamental form, lapse and phi^2 term. For k = diag(-1,0) no pair
   (a, P) on a grid removes the response. Control: for the round edge a = -1/2, P = 1 removes it as the cut-off goes away.

The proofs do not depend on the programs.
