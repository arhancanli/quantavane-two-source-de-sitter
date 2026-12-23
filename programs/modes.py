# Quasinormal modes, numerically: Kerr-de Sitter (Theorem 2, 3) and Myers-Perry-de Sitter with equal spins in D = 5 (Theorem 5). Needs mpmath.
# Frobenius series at the horizons and at the pole, Taylor steps in between, Newton's method, first in ordinary complex numbers and then with 14+2m digits.
# Printed for each mode: omega; m |omega - formula|, which must stay bounded; beta = -Im omega/kappa_-; the ratio of the coefficients of the non-smooth
# and of the smooth branch at the Cauchy horizon; and the two numbers of Theorem 3 (one for D = 5), which are integers if the non-smooth branch is absent.
# Control: the formulas with the real shift of the other dimension must fail. The program illustrates the theorems; the proofs do not use it.
# Usage: python3 modes.py [m1,m2,...]   azimuthal numbers, increasing, at least two, default 2,4
import cmath, sys
import mpmath as mp
MS = tuple(int(v) for v in sys.argv[1].split(',')) if len(sys.argv) > 1 else (2, 4)
mp.mp.dps = 14 + 2 * max(MS); TERMS = 3 * mp.mp.dps + 4; STEPS = 1 if max(MS) <= 4 else 3
bad = 0
def check(ok, text):
    global bad
    bad += not ok; print(("ok      " if ok else "FAILED  ") + text)

def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(q): r[i + j] += u * v
    return r
def shift(p, x):
    p = list(p)
    for i in range(len(p)):
        for j in range(len(p) - 2, i - 1, -1): p[j] += x * p[j + 1]
    return p
def ev(p, x):
    s = 0
    for c in reversed(p): s = s * x + c
    return s
def series(P, Q, rho, start, singular, N):
    """solution t^rho sum c_k t^k of P (P f')' + Q f = 0; singular: P has a simple zero at t = 0"""
    P2 = mul(P, P); PP = mul(P, [(i + 1) * P[i + 1] for i in range(len(P) - 1)]); s = 2 if singular else 0
    al = P2[s:]; be = PP[s // 2:]; c = list(start); L = max(len(al), len(be), len(Q)); pad = lambda v: v + [0] * (L - len(v)); al, be, Q = pad(al), pad(be), pad(list(Q))
    for k in range(len(c), N):
        t = 0
        if singular:
            for j in range(1, min(k, L - 1) + 1): g = rho + k - j; t += c[k - j] * ((al[j] * (g - 1) + be[j]) * g + Q[j])
            g = rho + k; c.append(-t / ((al[0] * (g - 1) + be[0]) * g + Q[0]))
        else:
            for j in range(min(k - 2, L - 1) + 1):
                i = k - 2 - j; t += be[j] * (i + 1) * c[i + 1] + Q[j] * c[i]
                if j: t += al[j] * (i + 2) * (i + 1) * c[i + 2]
            c.append(-t / (al[0] * k * (k - 1)))
    return c
def solve(P, Q, zeros, x0, rho, x1, high):
    """value and derivative at x1 of the branch |x-x0|^rho (1+...) at the zero x0 of P"""
    exp, log, N = (mp.exp, mp.log, TERMS) if high else (cmath.exp, lambda v: cmath.log(v).real, 48)
    dist = lambda x: min(abs(z - x) for z in zeros if abs(z - x) > 1e-13); step = lambda x: (x1 - x) if abs(x1 - x) <= dist(x) * .46 else dist(x) * .45 * (1 if x1 > x else -1)
    t = step(x0); p = shift(P, x0); p[0] = 0; c = series(p, shift(Q, x0), rho, [1], True, N)
    f = ev(c, t); d = ev([k * v for k, v in enumerate(c)][1:], t); e = exp(rho * log(abs(t))); f, d = e * f, e * (d + rho * f / t); x = x0 + t
    while abs(x1 - x) > 1e-13:
        t = step(x); c = series(shift(P, x), shift(Q, x), 0, [f, d], False, N); f = ev(c, t); d = ev([k * v for k, v in enumerate(c)][1:], t); x += t
    return f, d
W = lambda f, g: f[0] * g[1] - f[1] * g[0]
def root(P, x):
    dP = [(i + 1) * P[i + 1] for i in range(len(P) - 1)]
    for _ in range(12): x -= ev(P, x) / ev(dP, x)
    return x
def roots(P, lo, hi):
    """simple real roots of P in (lo, hi), by a sign search and Newton's method"""
    n = 4000; q = [float(c) for c in P]; v = [ev(q, lo + (hi - lo) * k / n) for k in range(n + 1)]
    return [root(P, mp.mpf(lo + (hi - lo) * (k + .5) / n)) for k in range(n) if v[k] * v[k + 1] < 0]
def report(m, w, form, other, km, lam, ratio, lattice, size):
    x, y, beta = m * abs(w - form), m * abs(w - other), -w.imag / km
    print("  m = %d: omega = %.10f %+.10f i, m|omega-formula| = %.4f, beta = %.5f (limit %.5f), non-smooth/smooth = %.3e = %.3f exp(-pi m (Omega_- - 1/b)/kappa_-), lattice numbers %s"
          % (m, w.real, w.imag, x, beta, lam / km / 2, ratio, ratio / size, ", ".join("%.3f%+.3fi" % (v.real, v.imag) for v in lattice)))
    return x, y, beta < .5, all(abs(v - mp.nint(v.real)) > 1e-3 for v in lattice), ratio

def newton(match, x):
    """zero of match(x, high) in one or two complex unknowns; the matrix of difference quotients is kept fixed in the last, precise steps"""
    n = len(x); e = 1e-7
    for it in range(12):
        F = match(x, False); J = [match([v + e * (i == j) for i, v in enumerate(x)], False) for j in range(n)]; J = [[(J[j][i] - F[i]) / e for j in range(n)] for i in range(n)]
        dx = step(J, F); x = [u - v for u, v in zip(x, dx)]
        if abs(dx[0]) < 1e-8: break
    x = [mp.mpc(v) for v in x]
    for it in range(STEPS): dx = step(J, match(x, True)); x = [u - v for u, v in zip(x, dx)]
    check(abs(dx[0]) < 1e-8, "Newton's method: last step %.0e" % abs(dx[0])); return x
def step(J, F):
    if len(F) == 1: return [F[0] / J[0][0]]
    det = J[0][0] * J[1][1] - J[0][1] * J[1][0]; return [(F[0] * J[1][1] - J[0][1] * F[1]) / det, (J[0][0] * F[1] - J[1][0] * F[0]) / det]
low = lambda v: [low(u) for u in v] if isinstance(v, (list, tuple)) else complex(v) if isinstance(v, (mp.mpc, complex)) else float(v)

def radial(P, Q, Z, rho, x, high):
    """logarithmic derivatives at x[3] of the branches with exponents rho at Z[1] = r_+ and Z[2] = r_c; their difference vanishes for a mode"""
    f = solve(P, Q, Z, Z[1], rho[1], x, high); g = solve(P, Q, Z, Z[2], rho[2], x, high); return f[1] / f[0] - g[1] / g[0]
def cauchy(P, Q, Z, rho):
    """|coefficient of the non-smooth branch / coefficient of the smooth branch| at Z[0] = r_-"""
    x = (Z[0] + Z[1]) / 2; f, s, n = solve(P, Q, Z, Z[1], rho[1], x, True), solve(P, Q, Z, Z[0], rho[0], x, True), solve(P, Q, Z, Z[0], -rho[0], x, True)
    return float(abs(W(f, s) / W(f, n)))

def kds(M, a, ms):
    M, a = mp.mpf(M), mp.mpf(a); X = 1 + a * a; P = [a * a, -2 * M, 1 - a * a, mp.mpf(0), mp.mpf(-1)]; z = roots(P, 0, 1); Z = z + [-sum(z)]
    D = lambda r: ev(P, r); dD = lambda r: ev([-2 * M, 2 * (1 - a * a), 0, -4], r); k = [abs(dD(r)) / (2 * X * (r * r + a * a)) for r in z]; Om = [a / (r * r + a * a) for r in z]
    lo, hi = float(z[1]), float(z[2]); Pf = low(P); g = lambda r: r * r / (Pf[0]**.5 + max(ev(Pf, r), 0)**.5)
    for _ in range(60): x1, x2 = (2 * lo + hi) / 3, (lo + 2 * hi) / 3; lo, hi = (lo, x2) if g(x1) < g(x2) else (x1, hi)
    rs = mp.findroot(lambda r: 2 * (a + mp.sqrt(D(r))) * mp.sqrt(D(r)) - r * dD(r) / 2, (mp.mpf(lo), mp.mpf(lo) * (1 + mp.mpf(10)**-8)), tol=mp.mpf(10)**(-2 * mp.mp.dps + 6))
    c = rs**2 / (a + mp.sqrt(D(rs))); b = a + c; B = mp.sqrt(1 + c * c); lam = mp.sqrt(3) * B * (rs**2 - a * c) / (X * rs * c * b); A0 = [mp.mpf(v) for v in mul([1, 0, -1], [1, 0, a * a])]
    print("Kerr-de Sitter, M = %s, a = %s: r_- = %.4f, r_+ = %.4f, r_s = %.4f, r_c = %.4f; lambda/kappa_+ = %.5f, lambda/kappa_- = %.5f" % (mp.nstr(M, 4), mp.nstr(a, 4), z[0], z[1], rs, z[2], lam / k[1], lam / k[0]))
    def data(x, m, high):
        w, K = x; q = (lambda v: v) if high else low; a1, X1, P1 = q(a), q(X), q(P); u = [m - a1 * w, 0, a1 * w]; u = mul(u, u); v = [X1 * (w * a1 * a1 - a1 * m), 0, X1 * w]; v = mul(v, v); A1 = q(A0)
        return q, P1, [v[i] - K * P1[i] for i in range(5)], q(Z), [-1j * (w - m * q(o)) / (2 * q(kk)) for o, kk in zip(Om, k)], A1, [K * A1[i] - X1**2 * u[i] for i in range(5)]
    def run(m):
        def match(x, high):
            q, P1, Q1, Z1, rho, A1, Q2 = data(x, m, high); f = solve(A1, Q2, [1, -1], q(mp.mpf(1)), q(mp.mpf(m) / 2), q(mp.mpf(0)), high)
            return [f[1] / f[0], radial(P1, Q1, Z1, rho, q(rs), high)]
        form = m / b + (1 - 1j) * lam / 2; w, K = newton(match, low([form, X * X * (m - a * form)**2 + mp.sqrt(3) * X * B * rs / b * m]))
        _, P1, Q1, Z1, rho, _, _ = data([w, K], m, True); t = [1j * (w - m * o) / kk for o, kk in zip(Om, k)]
        return report(m, w, form, m / b + (mp.sqrt(2) - 1j) * lam / 2, k[0], lam, cauchy(P1, Q1, Z1, rho), [t[1], t[0] + t[2]], mp.exp(-mp.pi * m * (Om[0] - 1 / b) / k[0]))
    return [run(m) for m in ms]

def five(mu, a, ms):
    mu, a = mp.mpf(mu), mp.mpf(a); C = [mu * a * a, -mu * (1 + a * a), mp.mpf(1), mp.mpf(-1)]; z = roots(C, 0, 1); dC = lambda y: ev([C[1], 2, -3], y)       # variable z = r^2
    h = lambda y: 1 + mu * a * a / y**2; Om = [mu * a / (y * y * h(y)) for y in z]; k = [abs(dC(y)) / (y**1.5 * mp.sqrt(h(y))) for y in z]
    G = lambda y: mu * a / (y * y * h(y)) + mp.sqrt(ev(C, y)) / (y**1.5 * h(y)); lo, hi = z[1], z[2]                # angular velocity of circular null orbits
    for _ in range(90): x1, x2 = (2 * lo + hi) / 3, (lo + 2 * hi) / 3; lo, hi = (lo, x2) if G(x1) > G(x2) else (x1, hi)
    b = 1 / G(lo); B = mp.sqrt(1 + b * b); zs = b * b / (2 * B * B); lam = (1 - a * (b - a) * mu / zs**2) / (B * mp.sqrt(zs))
    print("Myers-Perry-de Sitter, D = 5, mu = %s, a = %s: r_- = %.4f, r_+ = %.4f, r_s = %.4f, r_c = %.4f; lambda/kappa_+ = %.5f, lambda/kappa_- = %.5f" % ((mp.nstr(mu, 4), mp.nstr(a, 4)) + tuple(mp.sqrt(v) for v in (z[0], z[1], zs, z[2])) + (lam / k[1], lam / k[0])))
    def data(x, m, high):
        w = x[0]; q = (lambda v: v) if high else low; C1 = q(C); a1, m1 = q(a), q(mu)
        return q, C1, [v / 4 - (m * C1[i] / 2) for i, v in enumerate([0, m1 * (m - a1 * w)**2, -m * m, w * w + m * m])], q(z), [-1j * (w - m * q(o)) / (2 * q(kk)) for o, kk in zip(Om, k)]
    def run(m):
        def match(x, high): q, C1, Q1, Z1, rho = data(x, m, high); return [radial(C1, Q1, Z1, rho, q(zs), high)]
        form = m / b + (mp.sqrt(2) - 1j) * lam / 2; w, = newton(match, [complex(form)]); _, C1, Q1, Z1, rho = data([w], m, True)
        return report(m, w, form, m / b + (1 - 1j) * lam / 2, k[0], lam, cauchy(C1, Q1, Z1, rho), [sum(1j * (w - m * o) / (2 * kk) for o, kk in zip(Om, k))], mp.exp(-mp.pi * m * (Om[0] - 1 / b) / k[0]))
    return [run(m) for m in ms]

out = [kds('0.12', '0.11', MS), five('0.05', '0.09', MS)]
check(all(r[0] < .5 for rows in out for r in rows), "m |omega - formula| < 0.5 for all modes")
check(all(r[2] for rows in out for r in rows), "beta < 1/2 for all modes")
check(all(r[3] and r[4] > mp.mpf(10)**(6 - mp.mp.dps) for rows in out for r in rows), "the non-smooth branch is present, and no lattice number is an integer")
check(all(rows[-1][1] > 1.3 * rows[-2][1] > 2 * rows[-1][0] for rows in out), "control: with the real shift of the other dimension m |omega - formula| grows")
print("RESULT ALL CHECKS PASSED" if not bad else "RESULT %d FAILED" % bad)
