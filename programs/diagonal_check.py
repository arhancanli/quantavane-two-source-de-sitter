"""Second program for the ten-scalar sector of the so(p,q) theories (floating point, separate code).
1. The derivative formula for D (the closed form itself is checked exactly by diagonal_exact.py).
2. The non-negative remainders R of the proof at random points for every case, with controls that must fail.
3. Newton search for critical points with V > 0 from random starts: signature (3,3) must give the known point, (5,1), (4,2), (6,0) nothing."""
import itertools, sys, numpy as np
sys.argv = sys.argv[:1]; ok = []; rng = np.random.default_rng(3)
def check(t, v): ok.append(bool(v)); print(('ok      ' if v else 'FAILED  ') + t, flush=True)
ed = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def Amat(x):
    c = np.cosh(2*x); P = c.prod(-1); pi = np.sinh(2*x).prod(-1); A = np.zeros(x.shape[:-1] + (6, 6)); typ = {}
    for i, e in enumerate(ed):
        for j, f in enumerate(ed):
            k = set(e) & set(f)
            if i == j: A[..., i, i] = P
            elif not k: A[..., i, j] = -(1 + pi)
            else: r, = k; u, = {0, 1, 2, 3} - set(e) - set(f); A[..., i, j] = -c[..., r]*c[..., u]; typ[i, j] = (r, u)
    return A, P, pi, typ
def Dmat(x, mu):   # sum mu_u tanh(2x_u) d/d(2x_u) of A
    h = 1e-6; M = np.zeros(x.shape[:-1] + (6, 6)); t = np.tanh(2*x)
    c = np.cosh(2*x); A, P, pi, typ = Amat(x); z = t**2; T = (mu*z).sum(-1)
    for i in range(6):
        for j in range(6): M[..., i, j] = P*T if i == j else (-(mu.sum(-1))*pi if (i, j) not in typ else -c[..., typ[i, j][0]]*c[..., typ[i, j][1]]*(mu[..., typ[i, j][0]]*z[..., typ[i, j][0]] + mu[..., typ[i, j][1]]*z[..., typ[i, j][1]]))
    return M
q = lambda M, y: np.einsum('...ij,...i,...j->...', M, y, y)
x = rng.normal(size=(200, 4)); mu = rng.random((200, 4)); y = rng.normal(size=(200, 6)); h = 1e-5; num = sum(mu[:, u]*np.tanh(2*x[:, u])*(q(Amat(x + h*np.eye(4)[u])[0], y) - q(Amat(x - h*np.eye(4)[u])[0], y))/(4*h) for u in range(4)); s = np.abs(q(np.abs(Dmat(x, mu)), np.abs(y)))
check('derivative formula for D', (np.abs(num - q(Dmat(x, mu), y))/s).max() < 1e-7)
B = 60000
def sample(neg, sgn):
    x = rng.normal(size=(B, 4))*rng.choice([.03, .2, .6, 1.5], size=(B, 1)); x[rng.random((B, 4)) < .1*(sgn > 0)] = 0; x = np.abs(x)
    if sgn < 0: x[:, 0] *= -1; x = x[np.arange(B)[:, None], np.argsort(rng.random((B, 4)), 1)]
    y = np.abs(rng.normal(size=(B, 6)))*np.exp(rng.normal(size=(B, 6))*rng.choice([0, 1, 2], size=(B, 1))); y[:, list(neg)] *= -1; return x, y
def scale(x, y): return q(np.abs(Amat(x)[0]), np.abs(y))*(np.tanh(2*x)**2).sum(-1) + 1e-300
def R1(x, y):
    z = np.sort(np.tanh(2*x)**2, -1); al = z[:, 2] + z[:, 3]; A = Amat(x)[0]; return (q(Dmat(x, np.ones_like(x)), y) - al*np.einsum('bi,bij,bj->b', np.abs(y), A, y))/scale(x, y)
for neg, name in (((), '(6,0)'), ((0,), '(5,1)'), ((0, 5), '(4,2) opposite'), ((0, 1), '(4,2) adjacent')): m = R1(*sample(neg, 1)).min(); check('case 1, %s: R >= 0 at %d points, min %.1e' % (name, B, m), m > -1e-12)
check('control: signature (3,3) violates R >= 0', R1(*sample((0, 1, 2), 1)).min() < -1e-2)
def Rz(x, y, pat, four, f=1.):
    z = np.tanh(2*x)**2; A = Amat(x)[0]; best = None
    for c in ((1, 0), (0, 1)):
        ze = np.array([c[k] for k in pat], float); T = ze.sum(); M = (ze/z).sum(-1); good = T >= M*np.abs(np.tanh(2*x)).prod(-1) if len(four) == 4 else (T - 2*c[0]/np.cosh(2*x[:, 1])/np.cosh(2*x[:, 2]) >= M*np.abs(np.tanh(2*x)).prod(-1))
        r = q(Dmat(x, ze/z), y) - f*T*sum(y[:, e]*np.einsum('bj,bj->b', A[:, e], y) for e in four); r = r/(q(np.abs(A), np.abs(y))*(T + M)); best = np.where(good, r, -9) if best is None else np.maximum(best, np.where(good, r, -9))
    return best
m = Rz(*sample((0,), -1), (0, 0, 1, 1), (1, 4, 2, 3)); check('case 2(b): one of the two weights works and R >= 0, min %.1e' % m.min(), m.min() > -1e-12)
m = Rz(*sample((0, 1), -1), (0, 1, 1, 0), (2, 3)); check('case 2(c): one of the two weights works and R >= 0, min %.1e' % m.min(), m.min() > -1e-12)
check('control: with 1.2 T instead of T both cases fail', Rz(*sample((0,), -1), (0, 0, 1, 1), (1, 4, 2, 3), 1.2).min() < -1e-2 and Rz(*sample((0, 1), -1), (0, 1, 1, 0), (2, 3), 1.2).min() < -1e-2)
def newton(neg, n=1500):
    x = rng.normal(size=(n, 4))*.6*rng.random((n, 1)); y = np.abs(rng.normal(size=(n, 6))) + .1; y[:, list(neg)] *= -1; h = 1e-6
    def F(v):
        x, y = v[:, :4], v[:, 4:]; A = Amat(x)[0]; g = np.zeros((len(v), 10)); g[:, 4:] = np.einsum('bij,bj->bi', A, y)*y - 1; c, s = np.cosh(2*x), np.sinh(2*x)
        for u in range(4): g[:, u] = (q(Amat(x + h*np.eye(4)[u])[0], y) - q(Amat(x - h*np.eye(4)[u])[0], y))/(2*h)
        return g
    v = np.concatenate([x, y], 1); la = np.full(n, 1e-2); f = F(v); e = (f**2).sum(1)
    for it in range(60):
        J = np.stack([(F(v + 1e-6*np.eye(10)[k]) - F(v - 1e-6*np.eye(10)[k]))/2e-6 for k in range(10)], 2); H = J.transpose(0, 2, 1)@J; dg = np.einsum('bii->bi', H); w = v - np.linalg.solve(H + (la[:, None]*(dg + 1e-9))[:, :, None]*np.eye(10), np.einsum('bij,bi->bj', J, f)[:, :, None])[:, :, 0]
        w[:, :4] = np.clip(w[:, :4], -4, 4); f2 = F(w); e2 = (f2**2).sum(1); g = e2 < e; v[g] = w[g]; f[g] = f2[g]; e[g] = e2[g]; la = np.where(g, la*.3, la*4).clip(1e-13, 1e10)
    return v[e < 1e-14]
for neg, name in (((0, 1, 2), '(3,3)'), ((0,), '(5,1)'), ((0, 5), '(4,2) opposite'), ((0, 1), '(4,2) adjacent')):
    v = newton(neg); sig = [(a[4:] < 0).sum() for a in v]; new = [a for a, s in zip(v, sig) if s in (1, 2, 4, 5)]
    if name == '(3,3)': check('search from (3,3): %d hits, all at x = 0, |y| equal' % len(v), len(v) > 100 and np.abs(v[:, :4]).max() < 1e-3 and np.abs(np.abs(v[:, 4:]) - 2**-.5).max() < 1e-3)
    else: check('search from %s: %d hits, none with one or two negative y' % (name, len(v)), len(new) == 0)
print('RESULT ' + ('ALL CHECKS PASSED' if all(ok) else 'FAILED')); sys.exit(not all(ok))
