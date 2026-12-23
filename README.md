# Sign conditions for polynomials in four letters

Two programs check the same list of polynomial inequalities on an orthant. Each inequality is homogeneous in four letters z0, z1, z2, z3 >= 0.

| file | what it does |
| --- | --- |
| `prove.py` | first program: integer polynomials, Bernstein coefficients in floating point with an elementwise error bound |
| `prove2.py` | second program: other starting formulas, rational functions with gcd and factorisation, exact integer Bernstein coefficients |
| `search.py` | numerical search for a violation of the inequalities behind the criterion; proves nothing |

## The regions
Real numbers x1, x2, x3 (weights 1/x_i), eps = +1 or -1, S = x1+x2+x3, e = S/(1+eps S).

* `P`: eps = 1, all x_i > 0.
* `M1`, `M2`: eps = 1, x1 < 0 < x2, x3 and 1+S < 0, with e >= 3 and e <= 3.
* `N`: eps = -1, all x_i > 0 and S < 1.

## The conditions
The names are the names in `prove.py`. For every point there must be a pair (K0, N) from a fixed table, and for each row i a number lam_i in (0,1] and a number ph_i in {1, 1/2, 0} such that

* `L2`: the part of the trilinear form with one diagonal letter is at most lam_i e times the two quadratic forms;
* `K`: the quadratic form of row i is at least N lam_i e F_i at three nodes, and at least (lam_i e/5.8) F_i at a fourth;
* `kap` (if ph_i > 0): the product term, times ph_i, is at most K0 times the two quadratic forms;
* `half` (if ph_i < 1): the rest of the product term fits into the forms used in `L2`.

In addition: conditions that do not depend on the choice (copositivity of a 3x3 form in two cases, positivity of three 3x3 matrices for M1 and M2, and 0 <= rho <= e).
`fbar` proves the scalar inequality for every pair (K0, N) of the table.

The constants are guessed at the centre of a box in decimal arithmetic. The guess is not trusted: all conditions for the chosen constants are certified on the whole box, otherwise the box is cut.

## Run
    pip install -r requirements.txt
    python prove.py all prove
    python prove.py M1 fbar
    python prove2.py P prove        # the same for M1, M2, N ; --part A/B splits the orderings
    python prove2.py M1 fbar
    python prove2.py N match        # exact comparison of the two sets of starting formulas at random points

The last line of every run is `LAST ... ALL=True` or `ALL=False`, and the exit code is 0 only for `ALL=True`.

## Controls
`--control 1` multiplies the bound for the product term by 0.7, `--control 2` multiplies rho by 1.5 (in `prove2.py`: changes one sign), `--control 3` multiplies the bound in `L2` by 0.8.
With a control the program must print NOT PROVED; `--expect-fail` turns this into exit code 0. An error of the program is never counted as an expected failure.
