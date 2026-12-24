# Exact derivation (sympy) of the linearised static equations at Schwarzschild-de Sitter, Lambda = 3, used in Lemma 7.
# Lorentzian signature: g_tt = -f. Even modes: h_tt = f H0 Y, h_rr = H2 Y/f, h_ra = j d_aY, h_ab = r^2 K gamma_ab Y (G has been removed); L = l(l+1).
# With theta = i t this is h_theta theta = -f H0 Y as in the paper. The run takes a few minutes.
import sys
import sympy as sp
bad = 0
def check(name, ok):
    global bad
    ok = bool(ok); bad += (not ok); print(('OK      ' if ok else 'FAILED  ') + name, flush=True)
t, r, th, ph, L, m = sp.symbols('t r theta phi L m'); D = sp.diff; N = range(4); S = sp.simplify
f = 1 - 2*m/r - r**2; fp = D(f, r); x = [t, r, th, ph]
Y = sp.Function('Y')(th)
H0, H2, K, j = [sp.Function(n)(r) for n in ('H0', 'H2', 'K', 'j')]
g0 = [-f, 1/f, r**2, r**2*sp.sin(th)**2]
Ga = [[[((D(g0[a], x[q]) if a == p else 0) + (D(g0[a], x[p]) if a == q else 0) - (D(g0[p], x[a]) if p == q else 0))/(2*g0[a]) for q in N] for p in N] for a in N]
def linear_ricci(h):
    """matrix of the linearisation of Ric - 3g, as functions of h"""
    Dh = [[[S(D(h[p, q], x[a]) - sum(Ga[d][a][p]*h[d, q] + Ga[d][a][q]*h[p, d] for d in N)) for q in N] for p in N] for a in N]
    C = [[[(Dh[p][a][q] + Dh[q][a][p] - Dh[a][p][q])/(2*g0[a]) for q in N] for p in N] for a in N]
    tr = [sum(C[a][a][q] for a in N) for q in N]
    def E(p, q):
        return (sum(D(C[a][p][q], x[a]) + sum(Ga[a][a][d]*C[d][p][q] - Ga[d][a][p]*C[a][d][q] - Ga[d][a][q]*C[a][p][d] for d in N) for a in N)
                - (D(tr[q], x[p]) - sum(Ga[d][p][q]*tr[d] for d in N)) - 3*h[p, q])
    return E
h = sp.zeros(4)
h[0, 0] = f*H0*Y; h[1, 1] = H2*Y/f; h[2, 2] = r**2*K*Y; h[3, 3] = r**2*sp.sin(th)**2*K*Y; h[1, 2] = h[2, 1] = j*D(Y, th)
E = linear_ricci(h)
Y2 = -sp.cos(th)/sp.sin(th)*D(Y, th) - L*Y                      # equation of the spherical harmonics
Y3 = D(Y2, th).subs(D(Y, th, 2), Y2)
def red(X):
    X = sp.expand(S(X)).subs(D(Y, th, 3), Y3).subs(D(Y, th, 2), Y2)
    return S(X)
y0, y1 = sp.symbols('y0 y1')
def split(X):                                                   # coefficients of Y and of dY/dtheta
    X = sp.expand(sp.expand(X).subs(D(Y, th), y1).subs(Y, y0))
    return S(X.coeff(y0, 1)), S(X.coeff(y1, 1))
comp = {(p, q): red(E(p, q)) for p in N for q in range(p, 4)}
used = [(0, 0), (1, 1), (1, 2), (2, 2), (3, 3)]
check('the other components vanish', all(comp[k] == 0 for k in comp if k not in used))
Ett = split(comp[0, 0])[0]; Err = split(comp[1, 1])[0]; Era = split(comp[1, 2])[1]
A1, B1 = split(comp[2, 2]); A2, B2 = split(S(comp[3, 3]/sp.sin(th)**2))
trace = S(A1 + A2); free = S(B1 - B2)
set0 = lambda X, sub: S(X.subs(sub).doit())
P = 2*m + r**3 - r                                              # f = -P/r

# l >= 2
check('trace free equation, j = 0: a nonzero multiple of H2 - H0', S(set0(free, {j: 0}).subs(H2, H0).doit()) == 0 and set0(free, {j: 0}) != 0)
e = {n: S(X.subs(j, 0).doit().subs(H2, H0).doit()) for n, X in (('tt', Ett), ('ra', Era), ('trace', trace))}
Kp = sp.solve(e['ra'], D(K, r))[0]
check("(r,a) equation: f K' = (f H)'", S(f*Kp - D(f*H0, r)) == 0)
sK = lambda X: S(X.subs(D(K, r, 2), D(Kp, r)).subs(D(K, r), Kp))
ode = sp.solve(sK(e['tt']), D(H0, r, 2))[0]
lhs = D(r**2*f*D(H0, r), r).subs(D(H0, r, 2), ode)
check("(r^2 f H')' = (L + 6 r^2 + r^2 f'^2/f) H", S(lhs - (L + 6*r**2 + r**2*fp**2/f)*H0) == 0)
check('control: with -6 r^2 it is rejected', S(lhs - (L - 6*r**2 + r**2*fp**2/f)*H0) != 0)
last = sp.expand(S(sK(e['trace']).subs(D(H0, r, 2), ode)))
check('angular trace: the coefficient of K is L - 2', S(last.coeff(K) - (L - 2)) == 0)

# l = 1
one = {j: 0, H0: 0, L: 2}
tt1, ra1, tr1 = [set0(X, {j: 0}).subs(H0, 0).doit().subs(L, 2) for X in (Ett, Era, trace)]
Kp1 = sp.solve(S(ra1), D(K, r))[0]
s1 = lambda X: S(sp.expand(S(X)).subs(D(K, r, 2), D(Kp1, r)).subs(D(K, r), Kp1))
check("l = 1: K' is a multiple of H2", S(Kp1 - H2*(m + 2*r**3 - r)/(r*P)) == 0)
check('l = 1: the equations give (r^3-m)^2 H2 = 0', S(s1(tr1) + s1(2*r**3*tt1/P) - 2*(r**3 - m)**2*H2/(r*P)) == 0)
eta = sp.Function('eta')(r); X1 = -r**2*f*D(eta, r)             # xi^r = X1 Y, xi_a = r^2 eta d_aY
G0 = -X1*fp/f; G2 = S(f*(2*D(X1/f, r) + fp/f*X1/f)); GK = 2*X1/r - 2*eta
gauge = lambda X, c=1: S(X.subs(L, 2).subs(j, 0).doit().subs({H0: G0, H2: G2, K: c*GK}).doit())
check('l = 1: the Lie derivatives solve all equations', all(gauge(X) == 0 for X in (Ett, Err, Era, trace)))
check('control: with K of the wrong sign they do not', any(gauge(X, -1) != 0 for X in (Ett, Err, Era, trace)))

# l = 0
zero_l = lambda X: S(S(X.subs(j, 0).doit().subs(K, 0).doit()).subs(L, 0))
a0, b0, c0 = [zero_l(X) for X in (Ett, Err, trace)]
check("l = 0: (H0 - H2)' = 0", S(a0/f + f*b0 + f/r*(D(H0, r) - D(H2, r))) == 0)
check("l = 0: then (r f H2)' = 0", S(c0.subs(D(H0, r), D(H2, r)) - 2*D(r*f*H2, r)) == 0)

# odd modes: h_{r phi} = p(r) W(theta), W = sin(theta) Y'(theta), so W'' = cot W' - L W
pr = sp.Function('p')(r); W = sp.Function('W')(th)
h = sp.zeros(4); h[1, 3] = h[3, 1] = pr*W
X = sp.expand(S(linear_ricci(h)(1, 3))).subs(D(W, th, 2), sp.cos(th)/sp.sin(th)*D(W, th) - L*W)
check('odd modes: the (r,phi) equation is (L-2) p/(2 r^2) = 0', S(X - (L - 2)*W*pr/(2*r**2)) == 0)
print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS WENT WRONG' % bad)
sys.exit(1 if bad else 0)
