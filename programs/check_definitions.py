# Exact tests at rational points, starting only from the two functions H(r), G(x) of the solution and from the definitions of
# M, S, J, Q, c3, P3.  Python standard library, fractions only; first derivatives by exact automatic differentiation.
# Shares no code and no formula with check_identities.py.  Units: G3 = 1.  Theorem and equation numbers are those of the paper.
from fractions import Fraction as F
import random, sys
bad = 0; tally = {}
def check(name, ok):
    a = tally.setdefault(name, [0, 0]); a[0 if ok else 1] += 1
class D:                                                      # value and gradient with respect to (x1, r+, a^2, l, l3)
    __slots__ = 'v', 'g'
    def __init__(s, v, g=(F(0),) * 5): s.v = F(v); s.g = g
    def __add__(s, o): o = o if isinstance(o, D) else D(o); return D(s.v + o.v, tuple(a + b for a, b in zip(s.g, o.g)))
    def __neg__(s): return D(-s.v, tuple(-a for a in s.g))
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return -s + o
    def __mul__(s, o):
        if not isinstance(o, D): o = F(o); return D(s.v * o, tuple(a * o for a in s.g))
        return D(s.v * o.v, tuple(a * o.v + b * s.v for a, b in zip(s.g, o.g)))
    def __truediv__(s, o):
        if not isinstance(o, D): return s * (1 / F(o))
        i = 1 / o.v; return s * D(i, tuple(-b * i * i for b in o.g))
    def __rtruediv__(s, o): return D(o) / s
    def __pow__(s, n): return D(s.v ** n, tuple(n * s.v ** (n - 1) * a for a in s.g))
    __radd__ = __add__; __rmul__ = __mul__
def solution(kap, x1, rp, a2, l, l3):                         # q^2 and mu from H(r+) = 0 and G(x1) = 0 (two linear equations)
    g0 = 1 - kap * x1 ** 2 + a2 * x1 ** 4 / l3 ** 2
    q2 = (l * g0 / (rp * x1 ** 3) - rp ** 2 / l3 ** 2 - kap - a2 / rp ** 2) / (l ** 2 / rp ** 2 + l * x1 / rp)
    return q2, (g0 - q2 * x1 ** 4) / x1 ** 3
def basic(kap, x1, rp, a2, l, l3):                            # q^2, mu, Delta, abar^2, m = 8gM, s = 2gS/pi, j^2 = (4gJ)^2
    q2, mu = solution(kap, x1, rp, a2, l, l3)
    dG = -2 * kap * x1 - 3 * mu * x1 ** 2 + 4 * (a2 / l3 ** 2 - q2) * x1 ** 3
    De = -2 / dG; val = De.v if isinstance(De, D) else De     # Delta = 2/|G'(x1)|
    if val < 0: De = -De
    p = a2 * x1 ** 4 / l3 ** 2
    m = De ** 2 * (4 * p / x1 ** 2 - kap * (1 + p)); s = De * x1 * (rp ** 2 + a2 * x1 ** 2) / (l + rp * x1)
    return q2, mu, De, p, m, s, p * x1 ** 2 * l3 ** 2 * De ** 4 * (q2 * x1 + mu) ** 2
def solve(A, y):                                              # Gauss elimination with fractions
    n = len(y); M = [list(r) + [v] for r, v in zip(A, y)]
    for i in range(n):
        r = next((r for r in range(i, n) if M[r][i] != 0), None)
        if r is None: return None
        M[i], M[r] = M[r], M[i]; iv = 1 / M[i][i]; M[i] = [a * iv for a in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0: f = M[r][i]; M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return [M[i][n] for i in range(n)]
rnd = random.Random(20261223)
def ra(lo, hi, den=12): return F(rnd.randint(int(lo * den), int(hi * den)), den)
def theorem3(t, p, w, c, a8=8):
    k = (1 + t) * (1 + p * t) / (t * (1 + w)); B = k + 2 - 2 * p + c * w + c; L = 2 - p + p * (3 - p) * t + p * p * t * t
    N = 8 * w * L / (t * (1 + w) ** 2) + w * w * k * k / t * (1 + 8 * (1 - p) * t * t / ((1 + t) ** 2 * (1 + p * t)))
    return (N + c * w * (a8 * p + 2 * w / t * (k * (1 + w) + 2 - 2 * p) + c * w * (1 + w) ** 2 / t)) / (2 * B * B)
# ---------------------------------------------------------------- 1. derivatives of M at fixed S, J, Q, c3 or P3
# kappa = 1 and -1 only: for kappa = 0 a rescaling makes one of the five variables redundant; that case is the common boundary of the two.
count = {-1: 0, 1: 0}; charged = 0; tries = 0
while min(count.values()) < 40 and tries < 1200:
    tries += 1
    kap = min(count, key=count.get); hh = F(rnd.randint(1, 8), 9); nu = 2 * hh / (1 - hh * hh); U0 = (1 + hh * hh) / (1 - hh * hh)   # U = sqrt(1+nu^2) rational
    l3 = ra(.5, 2, 4); x1 = ra(.25, 1.5, 6); rp = ra(.25, 3, 6); l = nu * l3; P0 = ra(.1, 1.5, 10); a2 = P0 ** 2 * l3 ** 2 / x1 ** 4
    if kap < 0 and count[kap] % 3 == 0 and 1 / rp ** 2 != l * x1 / (rp * l3 ** 2):    # a point without charge: a^2 such that q = 0
        a2 = (l / (rp * x1 ** 3) * (1 - kap * x1 ** 2) - rp ** 2 / l3 ** 2 - kap) / (1 / rp ** 2 - l * x1 / (rp * l3 ** 2))
    q2, mu = solution(kap, x1, rp, a2, l, l3)
    if a2 <= 0 or q2 < 0 or 2 * kap * x1 + 3 * mu * x1 ** 2 == 4 * (a2 / l3 ** 2 - q2) * x1 ** 3: continue
    v = [D(val, tuple(F(i == n) for i in range(5))) for n, val in enumerate((x1, rp, a2, l, l3))]
    Q2D, MU, De, P, m, s, j2 = basic(kap, *v)
    nuD = v[3] / v[4]; U = D(U0, tuple(nu * g / U0 for g in nuD.g))
    M, S, J2 = m * U / 8, s * U / 2, j2 * U ** 2 / 16         # S in units of pi
    Q2 = (U * De * v[0]) ** 2 * Q2D; c3 = v[3] / U; P3 = U * 2 / (v[4] ** 2 * (U + 1))   # Q^2, c3 up to a number; P3 = 8 pi P_3
    lam = solve([[X.g[i] for X in (S, J2, Q2, c3, P3)] for i in range(5)], list(M.g))
    if lam is None: continue
    dS, dJ2, dQ2, _, dP = lam; count[kap] += 1; charged += q2 != 0
    p = P.v; t = (l3 / (rp * x1)) ** 2; w = nu * l3 / (rp * x1); c = q2 * x1 ** 4
    fac = 1 + a2 * x1 ** 2 / rp ** 2; dH = 2 * rp / l3 ** 2 + mu * l / rp ** 2 - 2 * (a2 + q2 * l * l) / rp ** 3
    check("dM/dS = T, first form of (2.40)", dS == De.v * (1 - p) * dH / (4 * fac))                       # pi dM/d(pi S)
    check("(dM/dJ)^2 = Omega_H^2", 4 * J2.v * dJ2 ** 2 == p * (1 / l3 + l3 / (x1 * rp) ** 2) ** 2 / fac ** 2)
    phi = (1 - p) * De.v * l / (4 * rp); dQ = 2 * U0 * De.v * x1 * dQ2     # both divided by q; dQ = phi would be the pair (2.42), (2.45)
    if q2 != 0:
        check("dM/dQ = 2/(1+a^2 x1^2/r+^2) times (2.45), with Q as in (2.42)", dQ == phi * 2 / fac)
        check("control: the factor 2/(1+a^2 x1^2/r+^2) left out is rejected", (dQ == phi) == (fac == 2 or p == 1))
    dif = 8 * dP / l3 ** 2 + nu ** 2 / 2 - (s.v / l3) ** 2    # (V_th/pi - s^2)/l3^2, V_3 = dM/dP_3
    check("(12), Theorem 3: V_th/pi - s^2 from the definitions", dif == theorem3(t, p, w, c))
    if q2 != 0: check("control: 7p for 8p in (12) is rejected", dif != theorem3(t, p, w, c, 7))
    if kap == -1:                                             # printed formulas; al = alpha^2
        z = l3 / (rp * x1); al = p / x1 ** 2; X = c                                  # formulas of S1, S2 as printed
        Gn = nu * z ** 3 * (X * (w + 1) - 1) + 1; Rn = z * (nu + al * (nu - z)) + 1
        Dn = 1 - al + t * (X + t * (nu ** 2 * X - al * ((nu ** 2 + 1) * X + 3)) + 2 * w * (2 * al + X + 1) + 3); An = al * (t * (w * X - 1) + 1) + 1
        check("S1 (2.52), M", m.v == 4 * Gn * (al + t * (4 * al * al * z * (nu - z) + al * (z * (4 * nu + nu * X * (w + 1) - z) + 4) + w + 1)) / Dn ** 2)
        check("S1 (2.53), S", (s.v / l3) ** 2 == (2 * z * An / Dn) ** 2)
        check("S1 (2.54), J^2", j2.v / l3 ** 2 == 16 * al * t * (al - al * t * t + (al + 1) * w * X * t * (w + 1) + t + 1) ** 2 * Rn * Gn / Dn ** 4)
        T2 = (z * (nu * X * t * (t * (al * (nu ** 2 + 1) + nu ** 2) + 2 * w + 1) - nu * (al * (t * t + 3) + t + 3) + 4 * al * z) - 2) * (al + t * (al * z * (-2 * nu + nu * X * (w + 1) + z) - w - 1)) / (z * (w + 1) * An * -Dn)
        if Dn * Rn > 0: check("S1 (2.56), T: equal after a change of the overall sign", 2 * dS * l3 == -T2 and T2 != 0 or T2 == 0 == dS)
        check("S1 (2.55), Q: twice (2.42)", De.v ** 2 * q2 * x1 ** 2 == 4 * X * (t * Rn / Dn) ** 2)
        if q2 != 0 and Dn * Rn > 0:
            f1 = al * t - (al + 1) * w - 1; f2 = al + t * (al * z * (-2 * nu + nu * X * (w + 1) + z) - w - 1)
            check("S1 (2.57), Phi = dM/dQ with Q as in (2.55)", dQ == nu * x1 ** 2 * z * f1 * f2 / ((w + 1) * An * Dn))
        A, V = al, nu * nu                                    # V_3 from appendix A of S1, any charge (X = chi^2)
        NV = (A * V, -2 * A * (A + 1) * nu, 2 * A * (A + V + 2) - V + 2, nu * (2 * A * A * (V + 2) + A * (2 * (V + 1) * X - V + 6) - V + 4),
              A * (2 * A * (V * (1 - X) - 2) + 2 * V * V * X + 7 * V - 4), nu * (2 * A * A * (-V * X + X - 3) + A * (-6 * V + 4 * X - 8) - V * (X + 3)),
              -V * V * (2 * X + 1) + 2 * A * A * (V * V * (X - 2) + V * (3 * X - 2) + 1) + A * V * (V * (X * X + X - 4) + 2 * (X + 1) ** 2),
              nu * (2 * A * A * (3 * V + (V * V + V - 2) * X + 2) + A * V * (2 * (V + 2) * X * X - (V - 1) * X + 3) - V * V * X),
              -A * V * ((V + 2) * X + 1) * (2 * A - V * X))
        def VA(e): return 2 * sum(n * z ** i for i, n in enumerate(NV)) / (e * A + t * (X + t * (V * X - A * ((V + 1) * X + 3)) + 2 * w * (2 * A + X + 1) + 3) + 1) ** 2
        check("S1 (A.1)-(A.11), V_3, with -alpha^2 for the first term of O_V", 8 * dP / l3 ** 2 == VA(-1))
        check("control: S1 (A.11) with +alpha^2 is rejected", 8 * dP / l3 ** 2 != VA(1))
        if q2 == 0:
            def V43(e1, e2):
                N1 = 2 * t * (1 + al * (1 - t)) ** 2 - 2 * w * (1 + e1 * al * (1 - t)) * (al + 2 * al * t * t - t * (2 + al)) + nu ** 2 * (al - t + 2 * al * t + al * t * t * (7 + 2 * t + 2 * al * (1 - 2 * t - t * t))) \
                    - nu ** 3 * z ** 3 * (1 + 2 * al) * (1 + 3 * t - al - 3 * al * t * t) - nu ** 4 * z ** 6 * (1 + 2 * al) ** 2
                return 2 * N1 / (1 + 3 * t + 2 * nu * z ** 3 - al * (1 + e2 * 4 * nu * z ** 3 + 3 * t * t)) ** 2
            M42 = lambda e, f: 4 * (1 - nu * z ** 3) * (t * (1 + w) + al * (1 + e * t + 4 * nu * z ** 3 * (1 + al) - (1 + 4 * al) * t * t)) / (1 + 3 * t + 2 * nu * z ** 3 - al * (1 + f * 4 * nu * z ** 3 + 3 * t * t)) ** 2
            check("S2 (42), M, with 1+4z^2 for 1 in the numerator and -4 nu z^3 in the denominator", m.v == M42(4, -1))
            check("control: S2 (42) with only one of the two changes is rejected", m.v not in (M42(0, -1), M42(4, 1)))
            check("S2 (43), V_3, with 1+alpha^2(1-z^2) in N_1 and -4 nu z^3 in the denominator", 8 * dP / l3 ** 2 == V43(1, -1))
            check("control: S2 (43) with only one of the two changes is rejected", 8 * dP / l3 ** 2 not in (V43(-1, -1), V43(1, 1)))
nder = sum(count.values())
# ---------------------------------------------------------------- 2. the inequalities at random points, l3 = 1
def diffs(kap, x1, rp, a2, l):
    q2, mu, De, p, m, s, j2 = basic(kap, x1, rp, a2, l, F(1)); W3 = 1 + m - s * s
    return q2, mu, p, s, W3, W3 - j2 / s ** 2, s ** 4 >= j2    # difference in (5.3), in (5.11), condition (S)
n = {}; lo3 = lo11 = F(9); tries = 0
while n.get('all', 0) < 2500 and tries < 12000:
    tries += 1; kap = rnd.choice((-1, 0, 1)); x1, rp = ra(.1, 4 if kap < 1 else 1.4), ra(.1, 4); a2 = (ra(0, 2, 20) * rnd.choice((1, F(1, 3), F(1, 10)))) ** 2 / x1 ** 4
    g0 = 1 - kap * x1 ** 2 + a2 * x1 ** 4; l0 = (rp ** 2 + kap + a2 / rp ** 2) * rp * x1 ** 3 / g0 if g0 > 0 else F(0)     # l0: no charge
    if l0 <= 0: continue
    l = l0 * rnd.choice((1, 1 + ra(0, 1), 1 + ra(0, 20))); q2, mu = solution(kap, x1, rp, a2, l, F(1))
    if q2 < 0 or 2 * kap * x1 + 3 * mu * x1 ** 2 == 4 * (a2 - q2) * x1 ** 3: continue
    q2, mu, p, s, W3, W11, cond = diffs(kap, x1, rp, a2, l); t = 1 / (rp * x1) ** 2; w = l / (rp * x1); c = q2 * x1 ** 4
    n['all'] = n.get('all', 0) + 1; n['charged'] = n.get('charged', 0) + (q2 > 0)
    if p < 4 and cond: check("Theorem 1 (ii): (5.11) under (S), abar^2 < 4", W11 > 0); n['S'] = n.get('S', 0) + 1
    if p <= 2: check("Theorem 3: V_th/pi > s^2 for abar^2 <= 2", theorem3(t, p, w, c) > 0)
    if p > 1: continue
    n[kap] = n.get(kap, 0) + 1
    check("Theorem 1 (i): (5.3), abar^2 <= 1", W3 > 0); check("Proposition 5: 2gS <= pi l3", s <= 1)
    if kap < 1:
        lo3 = min(lo3, W3); check("Theorem 2: difference in (5.3) >= 8/9", W3 >= F(8, 9))
        if cond: lo11 = min(lo11, W11); check("Theorem 2: difference in (5.11) > 0.866", W11 > F(866, 1000))
    ok = all(((1 - p) / y ** 2 + p * (2 - kap * x1 ** 2) / x1 ** 2 + p * (l * mu * y - q2 * l * l * y * y)) > 0 for y in (i / (8 * rp) for i in range(1, 9)))
    check("Lemma 6: the angle circle is spacelike at 8 radii >= r+", ok)
check("the sample is large enough", min(count.values()) >= 40 and n.get('all', 0) >= 2500 and n['S'] >= 300 and min(n[-1], n[0], n[1]) >= 30)
# ---------------------------------------------------------------- 3. exact points
def point(t1, P, K):                                          # chi = 0, z = 1, abar = P, Y = K-1-P^2 = x1^2, kappa = -1
    w = 2 * (1 + P * P) / F(K) - 1; Y = K - 1 - P * P; B = K + 2 - 2 * P * P
    m = 4 * (Y * (1 + P * P) + 4 * P * P) / B ** 2; s2 = K * K / B ** 2; j2 = 16 * P * P * K * K / B ** 4
    return w, Y, P * P / Y, 1 + m - s2 - j2 / s2, s2 * s2 >= j2
check("equality in (5.11): nu = 1/4, alpha^2 = 4/3, abar^2 = 4", point(1, F(2), F(8)) == (F(1, 4), F(3), F(4, 3), F(0), True))
check("abar^2 = 81/16: nu = 17/80, alpha^2 = 9/7, difference -64/225", point(1, F(9, 4), F(10)) == (F(17, 80), F(63, 16), F(9, 7), F(-64, 225), True))
check("just above abar^2 = 4 (abar = 2001/1000) (5.11) fails", point(1, F(2001, 1000), F(8004, 1000))[3] < 0)
check("kappa = 0, z = nu = 1, a = q = 0: difference 8/9 in (5.3)", diffs(0, F(1), F(1), F(0), F(1))[4] == F(8, 9))
check("Theorem 3 fails for abar^2 = 21/10 at small z, nu", theorem3(F(1, 10 ** 4), F(21, 10), F(1, 10 ** 10), F(0)) < 0)
for name, (yes, no) in tally.items(): bad += no; print('%s %5d of %5d  %s' % ('ok    ' if no == 0 else 'FAILED', yes, yes + no, name))
print('points with exact derivatives: %d (%d charged; kappa -1, 1: %d, %d); random points: %d (%d charged)' % (nder, charged, count[-1], count[1], n['all'], n['charged']))
print('smallest differences seen for kappa = -1, 0: %.4f in (5.3), %.4f in (5.11)' % (lo3, lo11))
print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS FAILED' % bad); sys.exit(bad > 0)
