# Interval certificates for D = n+2, one integer n >= 6 at a time
Two programs, written separately, check the same statement: `certL.cpp` and `coverB.cpp`.

## Notation
r_h = 1, N = n-1, s = r^-N, L = lambda r^2, f = 1-L-xs+qs^2, x = 1+q-lambda, B = the l = 2 constant of the master potential U, beta = B/n,
delta = q-beta^2, th = 2/((n+1)beta), sigma = 1+Bs, h = 1-beta s. Then x = 2beta-delta th, lambda = (1-beta)^2+delta(1+th).
For the static l = 2 solution p = -r f u'/(2u) put t = n(h-p)/sigma, E = p^2/f. With 1/k = max(1, sqrt(q)/beta):
- n sigma S_2/k = t[(n^2+4n-1)sigma-(n^2-1)] + N sigma t^2 + (E-1)[2n(n+1)-n(n+3)sigma] - n(n+3)sigma(1/k-1)E, S_A = k^2(1+t)^2 - E.
- z = 1-bL-cs-c's^2, b = N/(n+1), c and c' free numbers. W = sigma z^2 C_2[2f/z] is a polynomial of degree 5 in s.
- Lower bounds of t at the critical hole: t_h = (n-B)/(1+B) everywhere; t[f/z] = n(h-f/z)/sigma wherever z > 0 and W <= 0 from the outer horizon inwards.

## Statement checked for each n
Every hole with n/(n-2) < B < n, q > 0, below the extremal charge, has one of these properties:
1. U has no zero between the horizons;
2. for one pair (c, c') z > 0 and W has one sign between the horizons and does not vanish identically (such a hole is not the critical one);
3. at every point between the horizons S_2 >= 0 and S_A >= 0 for all p from 0 up to the bound given by t_h or by t[f/z]; for the second bound 1+t > 0 is tested.
The limits lambda -> 0, q -> extremal and r_c -> r_h lie inside the boxes.

## certL.cpp
Boxes in e = 1-beta and K = f'(1)/(N e beta) in [0,6]. Cells in r_h/r and L far from the hole, v = 1-s near it, k1/(k1+v) and its quotient by e at the hole. The formulas are divided by e with a slope arithmetic.
Every tested cell is recorded and compared with the full range by a separate routine. The closed parts of each box of holes must add up to all of it.
Controls: S_2 >= 3 lambda must fail; six artificial gaps and one dropped box of holes must be refused; no hole may have both signs of W.

## Second program (coverB.cpp)
Boxes in e and l = lambda/e in [0,2] (K >= 0 gives l <= e+2beta). Works from the hole outwards: first t_h as far as it is enough, from there to the outer horizon the bound f/z. Interval arithmetic with hardware rounding upwards.
All formulas are multiplied by powers of beta and z and divided by e by hand:
nu = 1/B, a = 1/(1+2nu/(1+mu)) (delta = e(l-e)a), mu = 1/n, G = (l-e)/beta, q = beta q^, c = beta c^, c^ = 1+e c1, c' = e beta c_p, phi = (1-L)/beta, y = (1-bL)/beta, m0 = nu/(nu+s), m1 = 1-m0, A = L/(e+L), H = 1-A:
W mu nu/(beta^2 (nu+s)^2 s (e+L)) = -(2beta/mu)m0^2 A(1-r^-2)B0 + m1 m0(H E2+A F2) + m1^2(H E3+A F3+s H W4+s^2 H W5), the terms are written out in the program.
Controls: rounding mode, S_2 >= 3 lambda, seven artificial gaps, one dropped box, and the signs of W against a direct solution of the static l = 2 equation.

## Run
`python3 check_identities.py`; `sh run_share.sh i m n1 n2` runs certL for all n from n1 to n2 with n mod m = i; `sh run_second.sh i m n1 n2` runs coverB. Every share must print `RESULT share ... CLOSED`.
