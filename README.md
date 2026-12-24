# Interval certificate for all dimensions D = n+2 >= 17 in one computation
Which harmonic of a charged black hole with a positive cosmological constant becomes unstable first. The variable mu = 1/n runs over the whole interval [0, 1/NMIN] with NMIN = 15; n is treated as a real number.
The case n = 15 (D = 17) belongs also to the computation for single dimensions. The end point mu = 0 is a point where all tested functions are defined; it stands for no dimension.

## Notation
r_h = 1, N = n-1, s = r^-N, L = lambda r^2, f = 1-L-xs+qs^2, x = 1+q-lambda, B = the l = 2 constant of the master potential, beta = B/n, e = 1-beta, nu = 1/B = mu/beta, k1 = f'(1)/N,
delta = q-beta^2, l = lambda/e, G = (l-e)/beta, K = k1/(e beta), g = G/beta, a0 = 1/(1+2nu/(1+mu)). Then delta = e beta a0 G and K = 2(1-nu)/(1-mu)-G(a0+(1+mu)/(1-mu)).
For the static l = 2 solution p = -r f u'/(2u): t = n(1-beta s-p)/(1+Bs), E = p^2/f, 1/k = max(1, sqrt(q)/beta),
S_2 and S_A as in the README of the programs for single dimensions, z = 1-bL-cs-c's^2, b = N/(n+1), W = (1+Bs) z^2 C_2[2f/z].

## Statement
For every real mu in (0, 1/NMIN] and every hole with lambda > 0, q > 0, k1 > 0, n/(n-2) < B < n one of these holds:
1. for one pair (c, c') z > 0 and W <= 0 between the horizons (W is a polynomial that never vanishes identically): the hole is not the critical one;
2. for one pair (c, c'), at every point between the horizons S_2 >= 0 and S_A >= 0 for all p from 0 up to the bound of p that belongs to t_h = (n-B)/(1+B), or up to f/z < (n+1)/n where z > 0 and W <= 0 from the outer horizon inwards.

## Charts (beta_1 = 0.35, g_M = 16)
1: e in [0, 0.65], l in [0, 2], mu in [0, 1/NMIN]. 2: beta in [0, 0.35], g in [-5, 16], nu in [0, 1]. 3: G in [0, 2.04], beta/G in [0, 1/16], nu in [0, 1], only property 1 is tested there.
q > 0 gives g >= -(1+2nu/(1+mu))/e > -5; K > 0 gives l <= 2 and G <= 2. Boxes with mu = beta nu > 1/NMIN or nu > 1-2mu contain no hole.

## Position
From the hole outwards: v = 1-s <= 1/2 with the free variables k1/(k1+beta v) and its quotient by e at the hole; s from 1/2 to 0.1; m0 = nu/(nu+s) up to MA = 0.98; then L or (1-L)/beta up to the outer horizon.
With Y = ln(1/s): (L-lambda)/beta = lambda (2/(1-mu)) nu Y phi1(2 beta nu Y/(1-mu)), phi1(x) = (e^x-1)/x. Only nu Y enters, so nothing is divided by mu. In the last part s/nu <= max e^{-k/nu}/nu with k = (1-mu) max((L-lambda)/(2beta), ln(L/lambda)/(2beta)).
All inequalities are multiplied by positive factors (powers of beta and z/beta, 1/(e+L), 1/(nu+s)^2, 1/(eK+v)^2, and 1/e, 1/beta or 1/G) so that they stay regular at mu = 0, beta = 0, nu = 0 and e = 0.
The term of W with L-lambda is replaced by a lower bound only where its factor has been shown to be >= 0 in the same cell.

## Programs
`allD.cpp`: `allD test` (comparison with the definitions at n = NMIN, 200, 1000), `allD control`, `allD cover c i m` (chart c, share i of m), `allD random k`: k random holes with real n between NMIN and 1000 NMIN; the box that closes around each hole is found, and the rule used there is checked from the definitions in floating point at 260 positions.
NMIN is an environment variable. The final job counts the 13 shares and the 14320 root boxes.
Interval arithmetic with hardware rounding upwards. The accepted cells must follow each other without a gap and the closed parts of each box must add up to all of it.
Controls: exact integers against the interval operations, a false lower bound for S_2, nine kinds of gaps, one dropped box.
`check_l3.cpp`: direct solution of the static equation for l = 2, 3, 4 (floating point): where l = 2 is critical, l = 3 and 4 do not grow; near the extremal hole with q = 14/(3D-4) l = 3 grows.
Every share prints one line `RESULT ... CLOSED`; the last job counts them.
