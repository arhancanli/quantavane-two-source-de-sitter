# Exact check (rational numbers, random points) of the identities used in the text. No packages.
from fractions import Fraction as F
import random, sys
random.seed(7)
class D:                                   # value and derivative along the flow
    def __init__(s, v, d=0): s.v, s.d = F(v), F(d)
    def __add__(a, b): b = b if isinstance(b, D) else D(b); return D(a.v + b.v, a.d + b.d)
    __radd__ = __add__
    def __neg__(a): return D(-a.v, -a.d)
    def __sub__(a, b): return a + (-(b if isinstance(b, D) else D(b)))
    def __rsub__(a, b): return (-a) + b
    def __mul__(a, b): b = b if isinstance(b, D) else D(b); return D(a.v * b.v, a.v * b.d + a.d * b.v)
    __rmul__ = __mul__
    def __truediv__(a, b): b = b if isinstance(b, D) else D(b); q = a.v / b.v; return D(q, (a.d - q * b.d) / b.v)
    def __rtruediv__(a, b): return D(b) / a
bad = 0; count = 0
def eq(a, b, text):
    global bad, count; count += 1
    if a != b: bad += 1; print('FALSE:', text)
rnd = lambda: F(random.randint(1, 60), random.randint(1, 30))
wrong = 0
for n in range(200):
    r, r1, H, H1, q = rnd(), rnd(), -rnd(), random.choice([-1, 1]) * rnd(), random.choice([-1, 1]) * rnd()
    p = (6 * (H1 * r * r1 + 3 * H * r1**2 + r * r) + q * q / 2 - 2 * q) / H1                 # (e3)
    r2 = (-q * r / 6 - H1 * r1) / H; H2 = q - 2; p1 = 6 * (r * r2 - 2 * r1**2)               # (e2), definition of q, (e1)
    r, r1, H, H1, q, p = D(r, r1), D(r1, r2), D(H, H1), D(H1, H2), D(q, p), D(p, p1)
    X = -H; s = r1 / (r * r); a = s * r; h = r * r * X; f = h * s * s; xi = 2 * f + r1 * (-H1) / r; Q = q - 6 * xi; B = 1 - f - xi; E = r * r * B; N = 3 * f - 1 + B; P = 6 * r * r1 - p
    dot = lambda x: x.d / a.v                                                               # d/d ln r
    eq(N.v, a.v * H1.v, 'N = s r H\''); eq(6 * E.v, H1.v * p.v - q.v**2 / 2 + 2 * q.v, '(i3)'); eq(X.v * a.v**2, f.v, 'X (sr)^2 = f'); eq(a.d, Q.v / (6 * X.v) + a.v**2, "(sr)'")
    eq(dot(f), 1 - f.v - B.v + Q.v / 3, "(1) f."); eq(dot(B), -2 * B.v + N.v * Q.v / (6 * f.v), '(1) B.'); K = 2 - 4 * B.v + Q.v / 2 + N.v**2 / f.v; eq(N.v * dot(Q), 6 * B.v * (r.v**2 - 4 * f.v) + Q.v * K, '(1) Q.')
    Y = -p / a - q; eq(Y.d, -P.v * Q.v / (6 * f.v), "Lemma Y (a)"); eq(P.d, 18 * r1.v**2, "P'")
    eq(Q.d, p.v + a.v * q.v - 12 * a.v * B.v + a.v * (3 * Q.v) - (2 * a.v + X.d / X.v) * Q.v, 'Lemma Y (b), general form of (i4)')
    # system of the first program, unnormalised: varpi = p + 6 s r xi
    w = p + 6 * a * xi; eq(Q.d, w.v + 2 * a.v * Q.v - 12 * a.v * B.v - X.d / X.v * Q.v, 'first program: g'); eq(w.d, Q.v / X.v * (r.v**2 + xi.v + a.v * X.d) + a.v**2 * (12 * B.v - 2 * Q.v), 'first program: w')
    eq(s.d, Q.v / (6 * r.v * X.v), "first program: s"); eq(B.d, -2 * a.v * B.v - X.d * Q.v / (6 * X.v), 'first program: b'); eq(H1.d, Q.v + 6 * xi.v - 2, "first program: X1")
    # system of the second program: y = -Y (times 1/d)
    y = -Y; eq(Q.d, a.v * (y.v + Q.v - 12 * B.v) - X.d / X.v * Q.v, 'second program: g'); eq(y.d, Q.v / X.v / a.v * (6 * r.v**2 + q.v - y.v) / 6, 'second program: y'); eq((1 / a).d, -1 - Q.v / (6 * X.v) / a.v**2, 'second program: v')
    # Lemma F: p' = r^4 Q/h, 6E' = H' p', H'' = q - 2, and Q' at Q = 0 in terms of Y
    eq(p.d, r.v**4 * Q.v / h.v, "p'"); eq(6 * E.d, H1.v * p.d, "E'"); eq(H1.d, q.v - 2, "H''"); eq(Q.d + a.v * (Y.v + 12 * B.v), Q.v * (a.v - X.d / X.v), "Q' + sr(Y + 12B) = Q (sr - X'/X)")
    eq(P.v, 6 * r.v**2 * a.v - p.v, 'P'); eq(-y.v, -(Q.v + w.v / a.v), 'y = Q + varpi/(sr)')
    # Lemma T+: Q/B at Q = 4B
    om = Q / B
    def omdot(Qv, Bv, fv, rv): Nv = 3 * fv - 1 + Bv; KK = 2 - 4 * Bv + Qv / 2 + Nv**2 / fv; return ((6 * Bv * (rv**2 - 4 * fv) + Qv * KK) / Nv - Qv / Bv * (-2 * Bv + Nv * Qv / (6 * fv))) / Bv
    eq(dot(om), omdot(Q.v, B.v, f.v, r.v), 'omega.'); eq(omdot(4 * B.v, B.v, f.v, r.v), 6 * r.v**2 / N.v + F(4, 3) * N.v / f.v, 'omega. at Q = 4B')
    # (4)
    nu = -Q / B; m = 1 / f; be = B / f; mu = r * r / f; nn = N / f; A1 = 6 * (mu.v - 4) / (nn.v * nu.v); A2 = nn.v * nu.v / 6
    eq(nn.v, 3 - m.v + be.v, 'n'); eq(dot(nu) / nu.v, -A1 + A2 + (2 * m.v - 4 * be.v - nu.v * be.v / 2) / nn.v + nn.v + 2, '(4) l.')
    eq(dot(f) / f.v, m.v - 1 - be.v * (1 + nu.v / 3), '(4) g.'); eq(dot(be), -be.v * (1 + A2 + m.v - be.v * (1 + nu.v / 3)), '(4) beta.'); eq(dot(mu) / mu.v, 2 - dot(f) / f.v, '(4) mu')
    # partial derivatives in Lemma C, by exact difference quotients of the right sides along one variable (l, g, beta), through dual numbers
    def rhs(l1, g1, b1):                   # l1 = dl, g1 = dg, b1 = dbeta: directions; returns derivatives of the three right sides
        NU, M, BE, MU = D(nu.v, nu.v * l1), D(m.v, -m.v * g1), D(be.v, b1), D(mu.v, -mu.v * g1); n_ = 3 - M + BE; a1 = 6 * (MU - 4) / (n_ * NU); a2 = n_ * NU / 6
        return ((-a1 + a2 + (2 * M - 4 * BE - NU * BE / 2) / n_ + n_ + 2).d, (M - 1 - BE * (1 + NU / 3)).d, (-BE * (1 + a2 + M - BE * (1 + NU / 3))).d)
    n_, v_, b_, m_, u_ = nn.v, nu.v, be.v, m.v, mu.v
    L, G, Bt = rhs(1, 0, 0), rhs(0, 1, 0), rhs(0, 0, 1)
    eq(L[0], A1 + A2 - v_ * b_ / (2 * n_), 'a'); eq(G[0], A1 * u_ / (u_ - 4) + (A1 + A2) * m_ / n_ + m_ - 2 * m_ / n_ * (1 + (m_ - 2 * b_) / n_) + m_ * v_ * b_ / (2 * n_**2), 'b_g'); eq(Bt[0], (A1 + A2) / n_ - v_ / (2 * n_) + 1 - 4 / n_ - (2 * m_ - 4 * b_) / n_**2 + v_ * b_ / (2 * n_**2), 'b_beta')
    eq(L[1], -b_ * v_ / 3, 'g. in l'); eq(G[1], -m_, 'g. in g'); eq(Bt[1], -(1 + v_ / 3), 'g. in beta'); eq(L[2], -b_ * (A2 - b_ * v_ / 3), 'beta. in l'); eq(G[2], -b_ * m_ * (A2 / n_ - 1), 'beta. in g'); eq(Bt[2], -(1 + A2 + m_) + b_ * (2 + v_ / 2), 'beta. in beta')
    wrong += Y.d == -P.v * Q.v / (5 * f.v)
print('identities checked:', count, 'false:', bad, '; control (wrong factor in Lemma Y) accepted', wrong, 'times'); print('RESULT', 'ALL IDENTITIES HOLD' if bad == 0 and wrong == 0 else 'FAILED'); sys.exit(bad != 0 or wrong != 0)
