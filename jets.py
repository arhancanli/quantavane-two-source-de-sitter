# Second program, independent of frame.py. NUMERICAL. No symmetry assumed, no curvature formula: at one point, unknown Taylor polynomials
# y^A (order K+1) and v_a (order K) with g_ab = eta_AB d_a y^A d_b y^B + v_a v_b through order K.  Gauss-Newton (minimum norm, damped), random starts.
# usage: jets.py MODE K SEED SECONDS [a]    MODE: kerr | true | bump | null (Kerr, starts near a null v: the Kerr-Schild form must be found)
import sys, time, itertools, numpy as np
from tower import Jets
MODE, K, seed, tmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); a = float(sys.argv[5]) if len(sys.argv) > 5 else 0.6; t0 = time.time()
eta = np.array([-1., 1, 1, 1]); rng = np.random.default_rng(seed); P = Jets(4, K); PY = Jets(4, K+1); nK, nK1 = P.n, PY.n; pairs = [(i, j) for i in range(4) for j in range(i, 4)]
def target():
    if MODE in ('kerr', 'null'):
        r0, X0 = 4.0, 0.45; c, m = P.const, P.m; r = P.var(1, r0); X = P.var(2, X0); R2 = m(r, r) + c(a*a); Sg = m(r, r) + a*a*m(X, X); s2 = c(1.) - m(X, X); G = 2*m(r, P.inv(Sg)); g = np.zeros((4, 4, nK))
        g[0, 0] = G - c(1.); g[0, 3] = g[3, 0] = -a*m(s2, G); g[3, 3] = m(s2, R2 + a*a*m(s2, G)); g[1, 1] = m(Sg, P.inv(R2 - 2*r)); g[2, 2] = m(Sg, P.inv(s2)); sc = [1., 1., 1/r0, 1/r0]
        for i in range(4):
            for j in range(4): g[i, j] *= sc[i]*sc[j]
        for k, mo in enumerate(P.mon): g[:, :, k] *= np.prod([sc[d]**mo[d] for d in range(4)])
        return g
    q = np.random.default_rng(500 + seed); v = q.normal(size=(4, nK))*.25*np.array([.6**sum(mo) for mo in P.mon]); v[:, 0] = q.normal(size=4)*.15; v[0, 0] = -.8; g = P.const(np.diag(eta)) + P.mul('a,b->ab', v, v)
    if MODE == 'bump': B = q.normal(size=g.shape)*.05; B[..., :5] = 0; g = g + B + np.einsum('abZ->baZ', B)
    return g
g = target(); rhs = np.array([g[i, j] for i, j in pairs]); pI = np.concatenate([np.full(len(t[0]), i) for i, t in enumerate(P.tab)]); pJ = np.concatenate([t[0] for t in P.tab]); pO = np.concatenate([t[1] for t in P.tab])
Der = np.zeros((4, nK, nK1))
for j, m in enumerate(PY.mon):
    for d in range(4):
        if m[d]: n = list(m); n[d] -= 1; Der[d, P.ix[tuple(n)], j] = m[d]
def mm(u): A = np.zeros((nK, nK)); np.add.at(A, (pO, pJ), u[pI]); return A
NY, NV = 4*nK1, 4*nK
def resid(x, jac=True):
    Y = x[:NY].reshape(4, nK1); V = x[NY:].reshape(4, nK); dY = np.einsum('dkj,Aj->Adk', Der, Y); F = np.zeros((10, nK))
    MY = [[mm(dY[A, d]) for d in range(4)] for A in range(4)]; MV = [mm(V[d]) for d in range(4)]; J = np.zeros((10*nK, NY+NV)) if jac else None
    for p, (i, j) in enumerate(pairs):
        F[p] = sum(eta[A]*MY[A][i]@dY[A, j] for A in range(4)) + MV[i]@V[j] - rhs[p]
        if jac:
            b = slice(p*nK, (p+1)*nK)
            for A in range(4): J[b, A*nK1:(A+1)*nK1] = eta[A]*(MY[A][i]@Der[j] + MY[A][j]@Der[i])
            J[b, NY+i*nK:NY+(i+1)*nK] += MV[j]; J[b, NY+j*nK:NY+(j+1)*nK] += MV[i]
    return F.ravel(), J
def norm(x): Y = x[:NY].reshape(4, nK1); V = x[NY:].reshape(4, nK)[:, 0]; e = np.einsum('dkj,Aj->Adk', Der, Y)[:, :, 0]; w = np.linalg.solve(e.T, V); return float(np.sum(w*w*eta))
print('START jets mode=%s K=%d seed=%d a=%g unknowns=%d equations=%d setup %.1fs' % (MODE, K, seed, a, NY+NV, 10*nK, time.time()-t0), flush=True); st = tim = nul = 0; low = []
g0 = g[:, :, 0]; w, U = np.linalg.eigh(g0); e0 = (U*np.sqrt(np.abs(w))).T; deg = np.array([sum(m) for m in P.mon])
while time.time() - t0 < tmax:
    b = rng.normal(size=3); b *= rng.uniform(0, .8)/np.linalg.norm(b) if MODE != 'null' else rng.uniform(.97, .995)/np.linalg.norm(b); ga = 1/np.sqrt(1-b@b); L = np.eye(4); L[0, 0] = ga; L[0, 1:] = L[1:, 0] = -ga*b; L[1:, 1:] += (ga-1)*np.outer(b, b)/(b@b)
    e = L@e0; nu = np.exp(rng.uniform(-2, 1)) if MODE != 'null' else .5/ga**2; V = (deg > 0)*rng.normal(size=(4, nK))*.1*.6**deg; V[:, 0] = np.sqrt(nu)*e[0]; e[0] = e[0]*np.sqrt(1+nu); Y = np.zeros((4, nK1))
    for d in range(4): m = [0]*4; m[d] = 1; Y[:, PY.ix[tuple(m)]] = e[:, d]
    x = np.concatenate([Y.ravel(), V.ravel()]); F, J = resid(x); n = np.linalg.norm(F); lam = 1e-2; it = 0
    while n > 1e-11 and it < 250 and time.time()-t0 < tmax:
        it += 1; H = J@J.T; ok = False
        for _ in range(14):
            q = x - J.T@np.linalg.solve(H + lam*np.eye(len(F)), F); n2 = np.linalg.norm(resid(q, False)[0])
            if n2 < n: ok = n2 < n*(1 - 1e-6); x = q; n = n2; lam = max(lam/5, 1e-15); break
            lam *= 4
        if not ok: break
        F, J = resid(x)
    st += 1; s = norm(x); big = np.abs(x).max()
    if n < 1e-9: tim += s < -1e-4; nul += abs(s) <= 1e-4
    low.append((n, s, big)); print('start %d: it %d residual %.2e  f^-1(v,v) = %+.5f  largest coefficient %.1e  t=%.0fs' % (st, it, n, s, big, time.time()-t0), flush=True)
print('RESULT jets mode=%s K=%d seed=%d a=%g starts=%d zeros_timelike=%d zeros_null=%d smallest=%s time=%.0fs' % (MODE, K, seed, a, st, tim, nul, ['%.1e' % l[0] for l in sorted(low)[:3]], time.time()-t0))
