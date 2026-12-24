# Interval tests, charged black holes with a Gauss-Bonnet term in six dimensions

This branch contains a computation with interval arithmetic. It tests one statement that is left open in Section 1.4 of "Low multipoles decide"
(https://github.com/arhancanli/quantavane-lovelock-de-sitter-stability, version 2.0). Nothing here is claimed before the last job prints `RESULT COMPLETE`.

## Statement under test
Static black holes with a round horizon in six-dimensional Einstein-Gauss-Bonnet-Maxwell theory, coupling alpha >= 0, cosmological constant Lambda <= 0,
lambda = Lambda/10, W(psi) = psi + alpha psi^2 - lambda, T = r^3 W'(psi), charge 0 <= Q^2 <= Q_ext^2 (the extremal hole and Lambda = 0 included), and T''(r_h) >= 0. Let at least one of these hold:

1. alpha >= r_h^2/20;
2. alpha <= r_h^2/20 and |lambda| r_h^2 <= 1;
3. alpha <= r_h^2/20, |lambda| r_h^2 >= 1 and Q^2 <= 0.85 Q_ext^2.

Then no perturbation with l >= 2 grows. If T''(r_h) < 0, tensor perturbations grow (Theorem 6(b) of the paper), so for these holes T''(r_h) >= 0 is the exact condition.
Not covered: alpha < r_h^2/20 together with |lambda| r_h^2 > 1 and Q^2 > 0.85 Q_ext^2.

## What is proved by whom
- Tensor type: Theorem 6(b) of the paper. Vector type: T. Takahashi, arXiv:1209.2867. No computation here.
- Scalar type: T. Takahashi's system of two equations (arXiv:1209.2867, (70)-(72), cited). Theorem 11 of the paper: if two functions theta, phi satisfy an inequality on all of r > r_h, no scalar mode grows.
  The programs prove this inequality for explicit theta, phi. Two choices are used: s = -g rf' with g = h/10 or g = (1+3h)/40, h = 1-r_h/r, phi = 0;
  and, for alpha <= r_h^2/20 and Q^2 >= 0.85 Q_ext^2, s = -(1-o) rf' with 1/o = 1.1+e^2/(32e+60), f phi = (gamma/2) (xi/(gamma+xi)) f/(rf'). For Q = 0 the system decouples: for the gravitational function the inequality is Theorem 9(ii) of the paper with
  B[s] >= 0 (the identity there is local, so it holds for Lambda <= 0 as well, on functions with compact support); for the electromagnetic function, zeta proportional to y sqrt(xi), the energy in the proof of Theorem 11 becomes, up to a positive factor, f (ry'-(m tau/H) y)^2 + gamma y^2 >= 0 as xi -> 0.
- Two conditions of Theorem 11 need no computation of their own. *rf' + s > 0*: near the horizon rf' > 0; at a first zero of rf' the tested expression is -(Xf/2)(g tau+(1-g)e) - (e(1-p)/(2+ep)) (f tau p)^2 < 0,
  so rf' has no zero where the expression is positive. (In the second choice the expression contains 1/(rf'); a box on which rf' could vanish is never accepted.) *R1 > 0* (second choice): the product R R1 is positive for all r > r_h, so R1 has no zero, and R1/gamma tends to 1 for r to infinity.
- Region r >= 10 r_h/3: a short estimate by hand, `far_bound.py` (exact fractions); the second choice has its own share `c1_far`.
- "Grows" means: an eigenfunction with eigenvalue -sigma^2 < 0 of the Friedrichs extension. For Lambda < 0 this fixes the boundary condition at infinity (the master variables vanish there); other boundary conditions are not treated. The electromagnetic mode with l = 1 is not treated.

## Lines
| job | line | meaning |
|---|---|---|
| control | `RESULT CONTROL PASSED` | rounding is outward; the tested expression agrees with Theorem 11, computed a second way in 90 digits; two shares that must stay open stay open; a missing part, a wrong name, a box limit and a deadline are noticed |
| share | `RESULT CLOSED name slice i of N: K of K parts` | the inequality is proved on all K boxes of this slice |
| share | `RESULT LEFT ...` | something is open; the job is red. This is not a counterexample |
| complete | `RESULT COMPLETE: all shares closed` | all jobs succeeded and the CLOSED lines contain every part of every share, and the shares meet (exact comparison of the end points). Only then is the statement tested completely |

Shares: a1 = case 1 (parameter A = 1-4 alpha|lambda| in [0.02,1]; smaller A or alpha > 3.02 r_h^2 is impossible with T''(r_h) >= 0); a2 and c1 = case 2, Q^2 below and above 0.85 Q_ext^2; a3 = case 3.
near1 and near2: r <= r_h/0.7, with h >= om and h <= om, om = 1-Q^2/Q_ext^2; mid: between; `neutral`: om >= 0.9.

One program, one method. The control job recomputes the formula independently, not the proof on the boxes.

Run one share by hand: `cd programs && ./run_share.sh a2_mid 0 1 3000`. Licence: LICENSE (text), LICENSE-CODE (programs).
