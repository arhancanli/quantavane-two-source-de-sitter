# Exact algebra (sympy) of a list of formulas.
# Every line is OK or FAILED. Controls are wrong formulas; a control is OK if the program rejects it.
import sys
import sympy as sp
bad = 0
def check(name, ok):
    global bad
    ok = bool(ok); bad += (not ok)
    print(('OK      ' if ok else 'FAILED  ') + name)
zero = lambda e: sp.simplify(e) == 0
r, b, c, x, q, Q = sp.symbols('r b c x q Q', positive=True)
R = sp.Rational

# Lemma 5: y = (r^3-b^3)/(3 r^2), d_s = V d_r, V^2 = f = 1 - 2m/r - r^2, 2m = b - b^3
f = 1 - (b - b**3)/r - r**2
y = (r**3 - b**3)/(3*r**2)
check('div(y Z) = V for the spheres of Schwarzschild-de Sitter', zero(sp.diff(r**2*y, r)/r**2 - 1))
lhs = lambda ff: 3*ff*(sp.diff(y, r) - y*sp.diff(ff, r)/(2*ff))          # 3 V^2 d_s(y/V)
B = 1 - x/2 - x**2/2 + R(3, 2)*x**3 - R(3, 2)*b**2*x*(1 + x + x**2)
check('formula for 3 V^2 d_s(y/V)', zero(lhs(f).subs(r, b/x) - (1 - x)*B))
check('the bracket at b^2 = 1/3 is (1-x)^2 (1+x)', zero(B.subs(b, 1/sp.sqrt(3)) - (1 - x)**2*(1 + x)))
check('control: opposite sign of the term with b^2 is rejected', not zero(lhs(f).subs(r, b/x) - (1 - x)*B.subs(b, sp.I*b)))

# surface gravities, equation (ratio), and equality in Proposition 2 for Schwarzschild-de Sitter: c^2 (1+q+q^2) = 1, b = q c
s = 1/sp.sqrt(1 + q + q**2)
kb = (1 - 3*b**2)/(2*b); kc = (3*c**2 - 1)/(2*c)
K = (1 + 2*q)/(q*(2 + q))
check('kappa_b/kappa_c = (1+2q)/(q(2+q))', zero((kb/kc).subs({b: q*s, c: s}) - K))
check('its derivative', zero(sp.diff(K, q) + 2*(1 + q + q**2)/(q**2*(2 + q)**2)))
phi = 2*(1 + q + q**2)/(2 + q)
W = (3*sp.Integer(1)*(c**3 - b**3)/3)/(kc*c**2)                          # Lambda int V/(kappa_c A_c), Lambda = 3
check('equality in the sufficient condition for every mass', zero(W.subs({b: q*s, c: s}) - phi))
check('control: the condition with the constant 2 instead is not an equality', not zero(W.subs({b: q*s, c: s}) - 2))
check('phi(0) = 1, phi(1) = 2', phi.subs(q, 0) == 1 and phi.subs(q, 1) == 2)
check('(3/2)(1-(1+q+q^2)/3) phi = 1-q^3', zero(R(3, 2)*(1 - (1 + q + q**2)/3)*phi - (1 - q**3)))

# Step 3: 4 pi int v G^(-5/3) dv for linear G, with G^(1/3) = rho from q to 1 (units r_c = 1)
rho = sp.symbols('rho', positive=True)
I = sp.integrate(sp.expand((rho**3 - q**3)*3*rho**2/rho**5), (rho, q, 1))/(1 - q**3)**2
check('integral in Step 3 is 3(1+q/2)/(1+q+q^2)^2', zero(I - 3*(1 + q/2)/(1 + q + q**2)**2))

# first variation for Reissner-Nordstroem-de Sitter: 2m = 2 mu(r) + Q^2/r at both horizons, sigma = 2Q^2/r^4, N = 2Q^2/r^4 on the spheres, 0 on the normal
D = Q**2/2*(1/b - 1/c)
half = 4*sp.pi*sp.integrate(Q**2/r**2, (r, b, c))                        # (1/2) int V sigma = 4 pi int (sigma/2) r^2 dr
yc = (c**3 - b**3)/(3*c**2)
right = R(1, 2)*yc*(2*Q**2/c**4)*4*sp.pi*c**2 + 4*sp.pi*sp.integrate(sp.expand(2*(y/r)*(2*Q**2/r**4)*r**2), (r, b, c))
check('RNdS: 8 pi D = (1/2) int V sigma', zero(8*sp.pi*D - half))
check('RNdS: (1/2) y_c int_c sigma + int V<N,DX> has the same value', zero(right - half))
check('control: without the term on the horizon c it has not', not zero(right - half - R(1, 2)*yc*(2*Q**2/c**4)*4*sp.pi*c**2))

# Section 9: the C-metric is a solution, Ric = 3 l alpha^2 g
T, z, X1, p, al, l, mu = sp.symbols('T z X1 p alpha l mu', positive=True)
def einstein(sign):
    G = 1 - X1**2 - 2*mu*X1**3; F = z**2 - 1 - sign*l - 2*mu*z**3; O = 1/(al**2*(X1 + z)**2)
    co = [T, z, X1, p]; g = [-F*O, O/F, O/G, O*G]
    Ga = [[[((sp.diff(g[a], co[k]) if a == j else 0) + (sp.diff(g[a], co[j]) if a == k else 0) - (sp.diff(g[j], co[a]) if j == k else 0))/(2*g[a])
            for k in range(4)] for j in range(4)] for a in range(4)]
    for j in range(4):
        for k in range(j, 4):
            ric = sum(sp.diff(Ga[a][j][k], co[a]) - sp.diff(Ga[a][j][a], co[k]) + sum(Ga[a][a][d]*Ga[d][j][k] - Ga[a][k][d]*Ga[d][j][a] for d in range(4)) for a in range(4))
            if not zero(ric - (3*l*al**2*g[j] if j == k else 0)): return False
    return True
check('the C-metric satisfies Ric = Lambda g with Lambda = 3 l alpha^2', einstein(1))
check('control: with the opposite sign of l it does not', not einstein(-1))
# the margin: X^2+XZ+Z^2 = X+Z and z_b z_c = w(1+w), w = z_b+z_c-1. Eliminate z_b z_c by hand, then divide by the relation for X, Z.
X, Z, w = sp.symbols('X Z w')
diff = sp.expand((w + Z)**2 - (X**2 - X*(1 + w) + w*(1 + w)) - (w + Z)*(X + 2*Z - 1))
rel = X**2 + X*Z + Z**2 - X - Z
check('(w+Z)^2-(X-z_b)(X-z_c) = (w+Z)(X+2Z-1)', sp.expand(diff + rel) == 0)
check('control: with X+2Z+1 it fails', sp.expand(diff + rel - 2*(w + Z)) != 0)
print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS WENT WRONG' % bad)
sys.exit(1 if bad else 0)
