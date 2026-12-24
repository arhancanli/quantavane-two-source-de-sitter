#!/usr/bin/env python3
"""Theorem 5, Theorem 6 (a) and Theorem 7. Exact algebra for a double zero of f at r=1, charged Gauss-Bonnet gravity W = psi + a psi^2 - lam (sympy).
A. The closed 2x2 matrix U_h against the printed potential (72) of arXiv:1209.2867 at leading order in f.
B. lam = -L <= 0, a >= 0: the Breitenlohner-Freedman determinant as a polynomial in a, L, g (gamma = 2(n+1)+g) and nu = n-3: sign of all coefficients.
C. Tensor threshold T'' = 0.   D. Neutral limit: threshold polynomial of the near-Nariai hole."""
import sympy as sp
n, a, L, lam, G, g, nu = sp.symbols('n a L lam gamma g nu')
Q2 = ((n - 1) + (n - 3) * a - (n + 1) * lam) / (n - 1); T = 1 + 2 * a; T1 = (n - 1) + 2 * (n - 3) * a
k = sp.together((n * (n - 1) * Q2 - T1) / T); T2 = (n - 1) * (n - 2) * T - 8 * a * (n - 1) + 2 * a * (6 - 2 * k)
# independent derivation of T1, T2, k from the series of f and psi at r = 1
r = sp.symbols('r'); M = 1 + a - lam + Q2; x = sp.symbols('x')
p1, p2 = sp.symbols('p1 p2'); ps = 1 + p1 * x + p2 * x ** 2 / 2
eq = sp.series(ps + a * ps ** 2 - lam - M * (1 + x) ** (-n - 1) + Q2 * (1 + x) ** (-2 * n), x, 0, 3).removeO()
s1 = sp.solve(eq.coeff(x, 1), p1)[0]; s2 = sp.solve(eq.coeff(x, 2).subs(p1, s1), p2)[0]
assert sp.simplify(s1 + 2) == 0                                       # f'(1) = -2 psi - psi' = 0
fpp = sp.simplify(-2 - 4 * s1 - s2); Ts = sp.series((1 + x) ** (n - 1) * (1 + 2 * a * (1 + s1 * x + s2 * x ** 2 / 2)), x, 0, 3).removeO()
assert sp.simplify(fpp / 2 - k) == 0 and sp.simplify(Ts.coeff(x, 1) - T1) == 0 and sp.simplify(2 * Ts.coeff(x, 2) - T2) == 0
tau = T1 / T; rho = 2 * tau - T2 / T1; m = G - n; eps2 = n * (n - 1) * Q2; A = 2 * G
Ug = G / n * (4 * m * T1 / (A * T) - T2 / T1); Ue = G * (1 + 4 * eps2 / (A * T)); Uc2 = m / n * T1 / A ** 2 * (4 * G * sp.sqrt(eps2) / T) ** 2
assert sp.simplify(Ug - (G * rho / n - 2 * tau)) == 0 and sp.simplify(Ue - (G + 2 * (k + tau))) == 0 and sp.simplify(Uc2 - 4 * m * tau * (k + tau) / n) == 0
print('A. closed form of U_h agrees with (72); k, T\', T\'\' agree with the series')
sub = {lam: -L, G: 2 * (n + 1) + g}
det = (G * rho / n - 2 * tau + k / 4) * (G + 2 * (k + tau) + k / 4) - 4 * m * tau * (k + tau) / n
P, D = sp.fraction(sp.together(det.subs(sub).subs(n, nu + 3))); Dv = D.subs({a: 1, L: 1, g: 1, nu: 1}); P = sp.Poly(sp.expand(P * sp.sign(Dv)), a, L, g, nu)
neg = [(mon, c) for mon, c in P.terms() if c < 0]; print('B. denominator', sp.factor(D), '; terms', len(P.terms()), '; negative coefficients', len(neg)); print('   ', neg[:8])
assert all(mon[0] == 0 for mon, c in neg)
P0 = sp.Poly(sp.expand(P.as_expr().subs(a, 0)), g); al, be, de = [sp.expand(P0.coeff_monomial(g ** j)) for j in (2, 1, 0)]; assert P0.degree() == 2
dis = sp.Poly(sp.expand(4 * al * de - be ** 2), L, nu); lead = sp.Poly(al, L, nu)
print('   all negative ones have a^0; a^0 part is al g^2 + be g + de; negative coefficients of al:', len([1 for c in lead.coeffs() if c < 0]), ', of de:', len([1 for c in sp.Poly(de, L, nu).coeffs() if c < 0]), ', of 4 al de - be^2:', [(mo, c) for mo, c in dis.terms() if c < 0][:8], 'of', len(dis.terms()), 'terms')
print('   al =', sp.factor(al), ' be =', sp.factor(be), ' de =', sp.factor(de))
tr = sp.fraction(sp.together((G * rho / n - 2 * tau + k / 4).subs(sub).subs(n, nu + 3))); Pt = sp.Poly(sp.expand(tr[0] * sp.sign(tr[1].subs({a: 1, L: 1, nu: 1, g: 1}))), a, L, g, nu); print('   upper left entry + k/4: negative coefficients', [(mo, c) for mo, c in Pt.terms() if c < 0][:6])
C = sp.expand(sp.simplify(T2 * T).subs(lam, -L)); print('C. T\'\'T =', sp.collect(sp.expand(C), a)); assert sp.expand(C.subs(L, 0) - ((n - 1) * (n - 2) - 12 * (n - 2) * a - 8 * (n - 3) * a ** 2)) == 0
l0 = (n - 1 + (n - 3) * a) / (n + 1); J = sp.simplify((rho / tau).subs(lam, l0)); t = 4 * a / (1 + 2 * a); assert sp.simplify(k.subs(lam, l0) + tau) == 0 and sp.simplify(J - (n * (n - 1) - 3 * n * t + 3 * t ** 2) / (n - 1 - t) ** 2) == 0
lk = sp.solve(sp.together(k).as_numer_denom()[0], lam)[0]; g2 = 2 * (n + 1); J2 = sp.simplify((rho / tau).subs(lam, lk)); ta = tau
cor = sp.together((g2 * J2 / n - 2) * (g2 + 2 * ta) - 4 * (n + 2) * ta / n); num, den = sp.fraction(cor); num = sp.factor(num)
print('E. triple zero (k=0), l=2: lam =', sp.factor(lk), '; determinant/tau numerator:', num, '; denominator', sp.factor(den))
for nn in range(3, 10): print('   D=%d: a where the sign changes:' % (nn + 2), [sp.nsimplify(z) if z.is_rational else round(float(z), 5) for z in sp.real_roots(sp.Poly(num.subs(n, nn), a)) if z > 0], '; sign for large a', sp.sign(sp.limit(cor.subs(n, nn), a, sp.oo)))
assert sp.simplify(sp.limit(cor, a, sp.oo) - 4 * (4 * (n - 1) ** 2 - (n + 2) * (n - 3) ** 2) / (n * (n - 3))) == 0
print('D. neutral double horizon: k = -tau, J as in the text'); print('RESULT ALL CHECKS PASSED')
