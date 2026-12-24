# A second route to the equations of Lemma 7 for even l >= 2: the static equations in three dimensions, S/V = Ric - Hess V/V + (Lap V/V) g = 0 and R = 6,
# to first order in e, for g = (1+eHY)/f dr^2 + r^2(1+eKY)(dth^2 + sin^2 dph^2), V^2 = f(1-eHY). H, K are Taylor polynomials at r0 = 1/2 whose
# coefficients follow from the equations of the paper; H(r0) = h0, H'(r0) = h1 are free and K(r0) = k0 is found from one equation. Exact, m = 1/7.
import sys
import sympy as sp
e, r, t, p = sp.symbols('e r t p'); D = sp.diff; Q = sp.Rational; N = range(3); bad = 0
m = Q(1, 7); f = 1 - 2*m/r - r*r; fp = D(f, r); r0 = Q(1, 2)
h0, h1, k0 = sp.symbols('h0 h1 k0')
def check(name, ok):
    global bad
    ok = bool(ok); bad += (not ok); print(('OK      ' if ok else 'FAILED  ') + name, flush=True)
def satisfied(l, c):
    """c = 6 is the equation of the paper: (r^2 f H')' = (L + c r^2 + r^2 f'^2/f) H"""
    Y = sp.legendre(l, sp.cos(t)); L = l*(l + 1); H = sp.Function('H')(r)
    H2 = ((L + c*r*r + r*r*fp**2/f)*H - D(r*r*f, r)*D(H, r))/(r*r*f)
    H3 = D(H2, r).subs(D(H, r, 2), H2)
    K1 = D(H, r) + fp/f*H                                                # f K' = (f H)'
    K2 = D(K1, r).subs(D(H, r, 2), H2)
    val = lambda E: E.subs(D(H, r), h1).subs(H, h0).subs(r, r0)
    x = r - r0
    Hj = h0 + h1*x + val(H2)*x**2/2 + val(H3)*x**3/6
    Kj = k0 + val(K1)*x + val(K2)*x**2/2
    B = r*r*(1 + e*Kj*Y); g = [(1 + e*Hj*Y)/f, B, B*sp.sin(t)**2]; X = [r, t, p]
    lin = lambda E: D(E, e).subs(e, 0)
    trunc = lambda E: E.subs(e, 0) + e*lin(E)
    Ga = [[[trunc(((D(g[i], X[k]) if i == j else 0) + (D(g[i], X[j]) if i == k else 0) - (D(g[j], X[i]) if j == k else 0))/(2*g[i]) + 0*e) for k in N] for j in N] for i in N]
    dP = [fp/(2*f) - e*D(Hj, r)*Y/2, -e*Hj*D(Y, t)/2, sp.Integer(0)]     # d log V to first order
    ric = lambda j, k: sum(D(Ga[i][j][k], X[i]) - D(Ga[i][j][i], X[k]) + sum(Ga[i][i][d]*Ga[d][j][k] - Ga[i][k][d]*Ga[d][j][i] for d in N) for i in N)
    hes = lambda j, k: D(dP[j], X[k]) + dP[j]*dP[k] - sum(Ga[d][j][k]*dP[d] for d in N)
    lap = sum(hes(i, i)/g[i] for i in N)
    at = lambda E: sp.expand(lin(E).subs(r, r0).subs(t, sp.atan(Q(3, 4))))    # cos t = 4/5, sin t = 3/5
    out = [at(ric(j, k) - hes(j, k) + (lap*g[j] if j == k else 0)) for j, k in ((0, 0), (0, 1), (1, 1), (2, 2))]
    out.append(at(sum(ric(i, i)/g[i] for i in N)))
    with_k = [o for o in out if o.coeff(k0) != 0]
    if not with_k: return False                                          # K(r0) has to be determined
    kk = sp.solve(with_k[0], k0)[0]
    print('        l = %d, c = %d: K(r0) =' % (l, c), kk)
    return all(sp.expand(o.subs(k0, kk)) == 0 for o in out)
check('l = 2: all five equations hold', satisfied(2, 6))
check('l = 3: all five equations hold', satisfied(3, 6))
check('control: without the term 6 r^2 they do not', not satisfied(2, 0))
check('control: with -6 r^2 they do not', not satisfied(2, -6))
print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS WENT WRONG' % bad)
sys.exit(1 if bad else 0)
