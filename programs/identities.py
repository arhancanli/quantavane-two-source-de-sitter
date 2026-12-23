# Exact check of the equations of Sections 2, 4 and 5 of the paper: random solutions as Taylor series with rational coefficients.
# Names as in the paper: r = area radius, a function of the coordinate z; H; q = H''+2; p = q'; h = -r^2 H; s = r'/r^2; f = h s^2; G = h'/r^2;
# xi = s r G; Q = q - 6 xi; B = 1 - f - xi; E = r^2 B. Primes are d/dz. Units m = 1.
from fractions import Fraction as F
import random, sys
random.seed(11); N = 9
def mul(a, b):
    n = min(len(a), len(b)); return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(n)]
def add(*A): return [sum(c) for c in zip(*A)]
def sc(c, a): return [F(c) * t for t in a]
def inv(a):
    b = [1 / a[0]]
    for k in range(1, len(a)): b.append(-sum(a[i] * b[k - i] for i in range(1, k + 1)) / a[0])
    return b
def D(a): return [k * a[k] for k in range(1, len(a))]
def const(c): return [F(c)] + [F(0)] * (N + 4)
def rnd(): return F(random.choice([-1, 1]) * random.randint(1, 40), random.randint(7, 23))
def same(a, b): n = min(len(a), len(b)); return n > 0 and a[:n] == b[:n]

def extend(r, H):
    "equations (2), (3) give all higher Taylor coefficients from r, r', H, H', H'', H'''"
    r, H = r[:], H[:]
    for n in range(N):
        q = [(k + 2) * (k + 1) * H[k + 2] + (2 if k == 0 else 0) for k in range(n + 1)]
        t = sum(i * H[i] * (n + 2 - i) * r[n + 2 - i] for i in range(1, n + 2)) + sum(H[i] * (n + 2 - i) * (n + 1 - i) * r[n + 2 - i] for i in range(1, n + 1)) \
            + sum(q[i] * r[n - i] for i in range(n + 1)) / 6
        r.append(-t / (H[0] * (n + 2) * (n + 1)))
        H.append(6 * sum(r[i] * r[n + 2 - i] * ((n + 2 - i) * (n + 1 - i) - 2 * i * (n + 2 - i)) for i in range(n + 3)) / F((n + 4) * (n + 3) * (n + 2) * (n + 1)))
    return r[:N + 1], H[:N + 1]
def solution():
    r = [abs(rnd()), rnd()]; H = [-abs(rnd()), rnd(), rnd() / 2]; q0 = 2 * H[2] + 2
    p0 = (6 * (H[1] * r[0] * r[1] + 3 * H[0] * r[1] ** 2 + r[0] ** 2) + q0 ** 2 / 2 - 2 * q0) / H[1]              # the constraint (4)
    return extend(r, H + [p0 / 6])
def functions(r, H):
    r1, H1 = D(r), D(H); q = add(D(H1), const(2)); ir = inv(r); s = mul(r1, mul(ir, ir)); h = sc(-1, mul(mul(r, r), H)); f = mul(h, mul(s, s))
    G = mul(D(h), mul(ir, ir)); xi = mul(s, mul(r, G)); B = add(const(1), sc(-1, f), sc(-1, xi))
    return dict(r=r, r1=r1, H=H, H1=H1, q=q, p=D(q), s=s, h=h, f=f, G=G, xi=xi, Q=add(q, sc(-6, xi)), B=B, E=mul(mul(r, r), B), ir=ir, ih=inv(h))
def identities(change=0):
    v = functions(*solution()); r, r1, H, H1, q, p, s, h, f, G, xi, Q, B, E, ir, ih = (v[k] for k in 'r r1 H H1 q p s h f G xi Q B E ir ih'.split())
    if change: Q = add(Q, sc(F(change), xi))
    r2 = mul(r, r); sr = mul(s, r); r4h = mul(mul(r2, r2), ih); W = mul(h, s); zeta = mul(xi, inv(f)); isr = inv(sr); dl = lambda a: mul(D(a), isr)        # dl = d/d ln r
    K = add(sc(F(1, 2), Q), sc(6, xi), const(-2), mul(mul(sr, H1), add(const(4), sc(-1, zeta))))
    # curvature from the usual formulas for ds^2 = -h dt^2 + dr^2/f + r^2 dOmega^2, with r as coordinate
    h_r, f_r = mul(D(h), inv(r1)), mul(D(f), inv(r1)); n = mul(h_r, inv(h))                                      # h'/h
    Rtt = sc(-F(1, 2), add(mul(f, add(mul(D(n), inv(r1)), sc(F(1, 2), mul(n, n)))), mul(sc(F(1, 2), f_r), n), sc(2, mul(mul(f, n), ir))))
    Rrr = sc(-F(1, 2), add(mul(f, add(mul(D(n), inv(r1)), sc(F(1, 2), mul(n, n)))), mul(sc(F(1, 2), f_r), n), sc(2, mul(f_r, ir))))
    Raa = mul(mul(ir, ir), add(const(1), sc(-1, f), sc(-F(1, 2), mul(r, add(mul(f, n), f_r)))))
    L = {'(4) constraint': (sc(6, E), add(mul(H1, p), sc(-F(1, 2), mul(q, q)), sc(2, q))),
         'Ricci tt': (mul(r2, Rtt), add(sc(F(1, 3), Q), sc(-1, B))), 'Ricci rr': (mul(r2, Rrr), sc(-1, B)), 'Ricci angles': (mul(r2, Raa), add(B, sc(-F(1, 6), Q))),
         "s'": (D(s), sc(F(1, 6), mul(r, mul(Q, ih)))), "p'": (D(p), mul(r4h, Q)), "p' second form": (D(p), add(sc(6, D(mul(r, r1))), sc(-18, mul(r1, r1)))),
         "G'": (D(G), sc(F(2, 3), add(const(3), sc(-3, f), sc(-1, q)))), "f'": (D(f), sc(F(1, 6), mul(sr, add(q, Q)))), "W'": (D(W), sc(F(1, 6), mul(r, q))), 'W': (W, sc(-1, mul(H, r1))),
         "s r H'": (mul(sr, H1), add(sc(2, f), sc(-1, xi))), "E'": (sc(6, D(E)), mul(mul(H1, r4h), Q)),
         'df/dl': (dl(f), add(const(1), sc(-1, f), sc(-1, B), sc(F(1, 3), Q))), 'dE/dl': (sc(6, mul(f, dl(E))), mul(mul(sr, H1), mul(r2, Q))),
         'd(r(f-1))/dl': (dl(mul(r, add(f, const(-1)))), mul(r, add(sc(-1, B), sc(F(1, 3), Q)))),
         'dzeta/dl': (mul(f, dl(zeta)), add(sc(-1, mul(xi, add(const(1), zeta))), sc(2, B), sc(-F(2, 3), Q), sc(-F(1, 6), mul(zeta, Q)))),
         "Q'": (D(Q), add(p, sc(6, mul(sr, add(xi, sc(F(2, 3), Q), sc(-2, B)))), sc(-1, mul(mul(r2, G), mul(Q, ih))))),
         "H'Q'": (mul(H1, D(Q)), add(sc(6, mul(B, add(r2, sc(-4, f)))), mul(Q, K)))}
    return [k for k, (a, b) in L.items() if not same(a, b)], len(L)
def corner():
    "Lemma 3(a): equations (2), (3) only, without the constraint, with Q = Q' = 0 at the point: Q'' = 24 B s^2 r^2"
    r, H = [abs(rnd()), rnd()], [-abs(rnd()), rnd()]; s = r[1] / r[0] ** 2; h = -r[0] ** 2 * H[0]; f = h * s * s
    G = (-2 * r[0] * r[1] * H[0] - r[0] ** 2 * H[1]) / r[0] ** 2; xi = s * r[0] * G; B = 1 - f - xi; p0 = -6 * s * r[0] * (xi - 2 * B)
    v = functions(*extend(r, H + [(6 * xi - 2) / 2, p0 / 6])); return v['Q'][0] == 0 == v['Q'][1] and 2 * v['Q'][2] == 24 * B * s * s * r[0] ** 2
def linear(change=0):
    "Section 5: a solution of the linear system (14) for (b, sigma) gives rho = diag(-c+e, -c-e, c, c), c = (b-sigma)/x^3, e = sigma/x^3, with div rho = 0 and L rho = mu rho"
    x0, mu = 1 + F(random.randint(1, 60), random.randint(7, 19)), F(random.randint(1, 50), 13)
    if 2 - 3 / x0 == 0: return True
    x = [x0, F(1), F(0), F(0)]; one = [F(1), F(0), F(0), F(0)]; w = inv(x); f = add(one, sc(-1, w)); n = add(sc(2, one), sc(-3, w)); z = mul(w, inv(f)); b, S = [rnd()], [rnd()]
    for k in range(2):
        rb = mul(w, add(sc(-1, b + [F(0)] * 3), mul(mul(n, inv(f)), S + [F(0)] * 3)))
        rS = mul(w, add(mul(mul(add(sc(mu, mul(x, x)), sc(-4, f)), inv(n)), b + [F(0)] * 3), mul(add(sc(2, inv(n)), sc(3 + F(change), one), sc(-1, z)), S + [F(0)] * 3)))
        b.append(rb[k] / (k + 1)); S.append(rS[k] / (k + 1))
    w3 = mul(w, mul(w, w)); c = mul(w3, add(b, sc(-1, S))); e = mul(w3, S); X = x0; X1 = X - 1
    d = lambda u: u[1]; lap = lambda u: (2 * X - 1) * u[1] / X ** 2 + X1 / X * 2 * u[2]
    mix = 2 * X1 / X ** 3 * (2 * c[0] + e[0])
    div = d(c) + d(e) + e[0] / (X * X1) + 2 / X * (2 * c[0] + e[0])
    Lc = lap(c) + 4 * c[0] / X ** 3 - mix; Le = lap(e) - 2 * e[0] / X ** 3 - e[0] / (X ** 3 * X1) - mix
    return div == 0 and Lc == mu * c[0] and Le == mu * e[0]
def decay():
    "Lemma 7: the equation of v = - d ln|E| / dr on a random solution"
    v = functions(*solution()); r, r1, H1, Q, E, f, xi, s = (v[k] for k in ('r', 'r1', 'H1', 'Q', 'E', 'f', 'xi', 's')); ir = v['ir']; i1 = inv(r1); zeta = mul(xi, inv(f)); m = add(sc(2, f), sc(-1, xi))
    V = sc(-F(1, 6), mul(mul(m, mul(r, Q)), inv(mul(f, E)))); K = add(sc(F(1, 2), Q), sc(6, xi), const(-2), mul(m, add(const(4), sc(-1, zeta)))); t = add(const(2), sc(-1, zeta))
    right = add(mul(V, V), sc(-1, mul(add(const(1), sc(-4, mul(f, mul(ir, ir)))), inv(f))), mul(V, add(ir, mul(mul(K, ir), inv(m)), mul(mul(D(t), i1), inv(t)))))
    return same(mul(D(V), i1), right) and same(V, sc(-1, mul(mul(D(E), i1), inv(E))))
if __name__ == '__main__':
    bad = 0; res = [identities() for _ in range(5)]; fails = sum((x[0] for x in res), []); bad += len(fails)
    print('5 random solutions, %d identities each, not satisfied: %s' % (res[0][1], fails or 'none'))
    for name, fn, n in (('second derivative of Q at a double zero', corner, 25), ('linear system and the operator L', linear, 60), ('equation of v in Lemma 7', decay, 5)):
        k = sum(not fn() for _ in range(n)); bad += k; print('%s, %d random points, not satisfied: %d' % (name, n, k))
    c = identities(F(1, 100))[0]; ok = len(c) >= 5; bad += not ok; print('control, Q changed by one percent of xi: %d identities are violated,' % len(c), 'as it must be' if ok else 'FAILED')
    c = sum(linear(F(1, 100)) for _ in range(20)); bad += c > 2; print('control, changed linear system: accepted at %d of 20 points,' % c, 'as it must be' if c <= 2 else 'FAILED')
    print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS DID NOT PASS' % bad); sys.exit(bad != 0)
