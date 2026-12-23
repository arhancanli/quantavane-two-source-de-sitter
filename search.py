# Search for points z = (b, nu, W) that satisfy all levels. NUMERICAL.  usage: search.py MODE SYM SEED SECONDS [a r x]
# MODE: kerr | true (manufactured metric, a solution exists) | bump (altered metric, none expected).  SYM: 0 = no symmetry assumed, 1 = v invariant under d_t and d_phi.
# One start = random z; stage 1: conditions (F) and level 2 (SYM=1: also invariance of v); stage 2 (SYM=0): plus level 3. Levenberg-Marquardt with numerical Jacobian.
import sys, time, numpy as np, tower as Tw, frame as Fr
np.seterr(all='ignore')
def residual(z, T, sg, KK, stage):
    y = np.concatenate([z[:3], [np.exp(z[3])], z[4:7]]); L = Fr.boost(y[:3]); nT = 3 if stage == 1 else 4
    s = Fr.St([Fr.trans(t, L) for t in T[:nT]], y[3], y[4:7], sg)
    if not s.d > 0: return None, s
    s.prep(); f = s.F(); r2 = Fr.level2(s); out = [f, r2]; c = Fr.rowscale(s)
    if KK:
        k0 = []
        for K, dK in KK:
            K = Fr.ETAinv(K, L); d = (L@dK@L.T)[0, 1:]; n = np.sqrt(K@K); out.append((s.a*K[0] + s.B@K[1:] - d)/n/c); k0.append(K)
        Y = k0[1][0]*k0[0] - k0[0][0]*k0[1]; out.append([s.l@Y[1:]/np.sqrt(Y@Y)/c])
    if stage == 2: out.append(Fr.level3(s))
    r = np.concatenate(out); return (r if np.isfinite(r).all() else None), s
def lm(z, T, sg, KK, stage, its, tend, tol):
    r, s = residual(z, T, sg, KK, stage); lam = 1e-2
    if r is None: return None
    n = np.linalg.norm(r)
    for it in range(its):
        if n < tol or time.time() > tend: break
        J = np.zeros((len(r), 7)); ok = True
        for i in range(7):
            h = 1e-6*max(1e-3, abs(z[i])) if i > 3 else 1e-6; zz = z.copy(); zz[i] += h; q, _ = residual(zz, T, sg, KK, stage)
            if q is None: ok = False; break
            J[:, i] = (q - r)/h
        if not ok: break
        D = np.linalg.norm(J, axis=0) + 1e-12; Js = J/D; done = True
        for _ in range(9):
            dz = -np.linalg.solve(Js.T@Js + lam*np.eye(7), Js.T@r)/D; dz *= min(1, .7/np.abs(dz[:4]).max()); q, s2 = residual(z + dz, T, sg, KK, stage)
            if q is not None and np.linalg.norm(q) < n: gain = 1 - np.linalg.norm(q)/n; z, r, n, s = z + dz, q, np.linalg.norm(q), s2; lam = max(lam/6, 1e-14); done = gain < 1e-5 and n > 1e-6; break
            lam *= 5
        if done: break
    return z, n, s
def run(mode, sym, seed, tmax, a=0.6, r=4.0, x=0.45, starts=10**9, verbose=True):
    t0 = time.time(); tend = t0 + tmax; rng = np.random.default_rng(seed); mr = np.random.default_rng(1000 + seed); KK = tr = None
    if mode == 'kerr': T, e, KK = Tw.kerr(a, r, x, 3)
    elif sym: T, e, KK, tr = Tw.manufactured_sym(mr, 3, bump=0.0 if mode == 'true' else 0.1)
    else: T, e, KK, tr = Tw.manufactured(mr, 3, bump=0.0 if mode == 'true' else 0.1)
    if not sym: KK = None
    c0 = np.sqrt(np.abs(T[0]).max()); n1 = n2 = hit = near = 0; best = []; print('START mode=%s sym=%d seed=%d a=%g r=%g x=%g' % (mode, sym, seed, a, r, x), flush=True)
    if tr is not None:
        zt = np.concatenate([tr[:3], [np.log(tr[3])], tr[4:]]); v = [residual(zt, T, sg, KK, 2)[0] for sg in (1, -1)]; print('true state: residual', ['%.1e' % np.linalg.norm(q) if q is not None else 'none' for q in v], 'z =', np.round(tr, 4), flush=True)
    while time.time() < tend and n1 < starts:
        d = rng.normal(size=3); d *= np.sinh(rng.uniform(0, 2))/np.linalg.norm(d); w = rng.normal(size=3); w *= c0*np.exp(rng.uniform(-4, 1))/np.linalg.norm(w); z = np.concatenate([d, [rng.uniform(-3, 3)], w]); sg = rng.choice([1, -1])
        q = lm(z, T, sg, KK, 1, 60, tend, 1e-9)
        if q is None: continue
        n1 += 1; z, n, s = q; ok1 = n < 1e-7; n2 += ok1; m = n
        if not sym:
            if not ok1: continue
            q = lm(z, T, sg, KK, 2, 40, tend, 1e-6)
            if q is None: continue
            z, m, s = q
        nul = 1/(1 + np.exp(z[3]))                          # f^-1(v,v) = -nu/(1+nu); nul -> 1 is the null limit
        good = m < (1e-5 if not sym else 1e-7); far = np.abs(z[:3]).max() > 30 or abs(z[3]) > 9; hit += good and not far; near += good and far
        best.append((m, z, far))
        if good and verbose and hit + near <= 12: print('  zero: residual %.1e nu/(1+nu)=%.3e b=%s W/c0=%s sign %d%s' % (m, 1 - nul, np.round(z[:3], 4), np.round(z[4:]/c0, 4), sg, ' (boost or nu at the edge: null limit)' if far else ''), flush=True)
    best.sort(key=lambda t: t[0]); inner = [b for b in best if not b[2]]
    print('smallest residuals, inside:', ['%.1e' % b[0] for b in inner[:5]], ' at the edge:', ['%.1e' % b[0] for b in best if b[2]][:3])
    if inner: print('best inside: nu=%.4g b=%s W/c0=%s' % (np.exp(inner[0][1][3]), np.round(inner[0][1][:3], 4), np.round(inner[0][1][4:]/c0, 4)))
    print('RESULT mode=%s sym=%d seed=%d starts=%d stage1_zeros=%d full_zeros_inside=%d zeros_at_edge=%d time=%.0fs' % (mode, sym, seed, n1, n2, hit, near, time.time() - t0), flush=True); return hit
if __name__ == '__main__':
    v = sys.argv; run(v[1], int(v[2]), int(v[3]), float(v[4]), *[float(q) for q in v[5:8]])
