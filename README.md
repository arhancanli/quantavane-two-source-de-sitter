# Interval tests of sign conditions for explicit functions on boxes
Three real parameters and one position; all statements below are inequalities between elementary functions, tested by interval arithmetic on boxes that cover the whole parameter range.

## Functions
Real parameters be in (0,1), nu in (0,1), ga; mu = be nu in (0, 1/NMIN], n = 1/mu, N = n-1, B = be n, e = 1-be, th = 2/((n+1) be), b = N/(n+1), bh = 1/max(1, sqrt(1+e ga)).
q = be^2(1+e ga), dl = q-be^2, x = 2be-dl th, la = e^2+dl(1+th), k1 = 1-q-la(n+1)/N, K = k1/(e be), G = be ga. Admissible: q > 0, la > 0, k1 > 0, nu < 1-2mu.
For s in (0,1]: L = la s^(-2/N), f = 1-L-xs+qs^2, sg = 1+Bs, g = bh/sg. The positions are the s with f > 0 that belong to the interval ending at s = 1.
A(p) = g[(n+1)^2(1-p)-(N/sg)p(n+1-np)+2(n+1)p^2/f]-(n+3)p^2/f, C(p) = g^2(n+1-np)^2-p^2/f.
For real c, c': z = 1-bL-cs-c's^2, W = (n+1)(1-(n-2)be s)z^2+sg(r f'z-f r z'-N f z-2f)+2N n be s f z, r = s^(-1/N).

## What is tested
For every admissible (be, ga, nu) one of
1. at every position A(p) >= 0 and C(p) >= 0 for all p from 0 to p1, where p1 = (1-s)(1+mu)/(1+nu), or p1 = f/z < (n+1)/n at positions such that z > 0 and W <= 0 there and at all smaller s (one pair c, c' for each parameter point);
2. for c' = 0: z > 0 and W <= 0 at all positions.
c = (1-b la)(nx-N be(1+la))/(n+1-n la), c' = 1-b la-c-w k1 with w from {0.6, 0.3, 0.8, -0.35, 0.45}.
"For all p" follows from two numbers at p1: A = R(p)+const p^2/f with R decreasing and convex, so A(p1) >= 0 and R(p1)+|R'(p1)|p1/2 >= 0 suffice; C decreases while n+1-np > 0.

## Charts
1: be in [0,1], ga in [-2,16], nu in [0,1] (16 x 36 x 8 root boxes). 2: G in [0,1], 1/ga in [0,1/16], nu in [0,1] (16 x 4 x 8), only test 2 there.
Why this is everything: K = 2(1-nu-G(1+nu))/(1-mu) >= 0 gives G <= 1. q > 0 gives ga > -1/e, la > 0 gives ga > -e/be^2; one of the two numbers is >= -2.
Useful forms: la = e l, l = e+G be(1+th); (1-la)/be = 1+e-e G(1+th); q/be = be+e G; c/be = (y0/D)(be(2nu+(1-mu)a)-th e G) with a = (1-la)/be, D = a+nu, y0 = a+th la.

## Position
From the outer end inwards: u = (2nu/(1-mu)) ln(1/s) (or L, and L/(e+L), if la is small) while m0 = nu/(nu+s) >= 0.97; m0 down to s = 1/32; s up to 1/2; v = 1-s down to 0.046875; then v/(K+v) down to 0.
The functions are multiplied by positive factors only (powers of z, f, be, 1/e, 1/(e+L), 1/(K+v), 1/(nu+s)); nothing is divided by z or f. In the first part s/nu <= max exp(-k/nu)/nu with k = (1-mu)u/2.

## Arithmetic
Round to nearest; the sign of the exact rounding error (two-sum, fused multiply-add) decides whether an end is moved by one unit in the last place. Exponential function, (e^x-1)/x and logarithm with proved remainders.
Every accepted cell of positions is recorded; a box counts only if the record runs through all parts without a gap. Root boxes have dyadic ends.

## Programs
`boxes.cpp`, `tests.inc`: `boxes control`, `boxes points k seed`, `boxes cover c i m`. `boxes sample k seed` with `rules.py`: the test that closed the box around a random point, checked from the definitions at 90 positions. `points.py`: compares printed enclosures with the definitions above in 360 digits. `coverage.py`: exact tiling of the parameter range by the closed root boxes, with three controls.
Compile: `c++ -std=c++11 -O2 -mfma -ffp-contract=off -o boxes boxes.cpp` (without -mfma on arm64).
