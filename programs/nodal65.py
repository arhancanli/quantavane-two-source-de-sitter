"""zero sets of the two null parts alpha, beta of the rotation field on one surface (condition (Z)).  count(S) -> dict"""
from solver_c import *
ZC = 0.12
# xi^perp = al k - be l on M (theta=pi). Zero sets of al and be, and sign of the crossing D_{xi^T} al on them.
def count(S):
    m, U, p, pr = S["m"], S["U"], S["p"], S["pr"]; h = 1e-6; rows = []
    def pos(s, ta, ps, th):
        x, y, z = p[0]+np.exp(s)*np.cos(ps)*np.cos(th), p[1]+np.exp(s)*np.cos(ps)*np.sin(th), np.exp(s)*np.sin(ps); l = np.sqrt(x*x+y*y+z*z)
        t = (sum(w*pr.T(l+KAP*k*z, 0) for w, k in zip(KW, KS)) if pr.T else 0)+np.exp(s)*ta; a = pr.A(l, 0) if pr.A else 0*l
        return np.stack([np.cos(a)*x-np.sin(a)*y, np.sin(a)*x+np.cos(a)*y, z, t])
    AL, BE, PS, Q1, Q2, YY, ZZ, XX = [], [], [], [], [], [], [], []
    for e, E in enumerate(m.ps):
        if e == 0: continue
        ta, p1, p2, r1, r2, s = m.fields(U, e); th = m.thq; Th = th[:, :, None]+0*s; Ps = E["psi"]+0*s; c = np.cos(Ps)
        X1 = (pos(s+h*p1, ta+h*r1, Ps+h, Th)-pos(s-h*p1, ta-h*r1, Ps-h, Th))/2/h; X2 = (pos(s+h*p2*c, ta+h*r2*c, Ps, Th+h)-pos(s-h*p2*c, ta-h*r2*c, Ps, Th-h))/2/h
        X = pos(s, ta, Ps, Th); eta = np.array([1, 1, 1, -1.])[:, None, None, None]; ip = lambda u, v: (eta*u*v).sum(0)
        g11, g12, g22 = ip(X1, X1), ip(X1, X2), ip(X2, X2); D = g11*g22-g12**2
        def split(v):
            a1, a2 = ip(v, X1), ip(v, X2); c1, c2 = (g22*a1-g12*a2)/D, (g11*a2-g12*a1)/D; return v-c1*X1-c2*X2, c1, c2
        dt = np.zeros_like(X); dt[3] = 1; u, _, _ = split(dt); u = u/np.sqrt(-ip(u, u))
        xi = np.stack([-X[1], X[0], 0*X[0], 0*X[0]]); J, c1, c2 = split(xi)
        # unit spacelike normal n: orthogonal to X1, X2, u (generalised cross product), oriented away from the outside: downwards = towards A
        M = np.stack([X1*eta, X2*eta, u*eta]); n = np.zeros_like(X)
        for i in range(4):
            idx = [j for j in range(4) if j != i]; A = M[:, idx]; n[i] = (-1)**i*(A[0,0]*(A[1,1]*A[2,2]-A[1,2]*A[2,1])-A[0,1]*(A[1,0]*A[2,2]-A[1,2]*A[2,0])+A[0,2]*(A[1,0]*A[2,1]-A[1,1]*A[2,0]))
        n = n/np.sqrt(ip(n, n)); 
        a, b = -ip(J, u), ip(J, n); AL.append(a+b); BE.append(b-a); PS.append(E["psi"]); Q1.append(c1); Q2.append(c2); YY.append(X[1]); ZZ.append(X[2]); XX.append(X[0]); rows.append(n)
    cat = lambda L: np.concatenate(L, 2).reshape(-1, sum(x.shape[2] for x in L)); al, be, c1, c2, Y, Z, Xx = map(cat, (AL, BE, Q1, Q2, YY, ZZ, XX)); nz = np.concatenate(rows, 3)
    ps = np.concatenate(PS); th = m.thq.reshape(-1); o = np.argsort(th); th = th[o]; al, be, c1, c2, Y, Z, Xx = (q[o] for q in (al, be, c1, c2, Y, Z, Xx)); os = np.argsort(ps); ps = ps[os]; al, be, c1, c2, Y, Z, Xx = (q[:, os] for q in (al, be, c1, c2, Y, Z, Xx))
    nzz = nz[2].reshape(len(th), -1)[o][:, os]; sg = np.sign(nzz); flip = -1.0 if np.median(sg) > 0 else 1.0; consistent = (abs(sg.sum()) == sg.size)
    al0, be0 = al, be
    if flip < 0: al, be = -be0, -al0
    res = {}
    for nm, f in (("alpha", al), ("beta", be)):
        ft = np.gradient(f, th, axis=0); fp = np.gradient(f, ps, axis=1); d = c1*fp+c2*ft; extra = wrong = tot = 0; nx = len(th)
        for j in range(len(ps)):
            n = 0
            for i in np.where(np.sign(f[:, j]) != np.sign(np.roll(f[:, j], -1)))[0]:
                i2 = (i+1) % nx; w = f[i, j]/(f[i, j]-f[i2, j]); g = lambda q: (1-w)*q[i, j]+w*q[i2, j]
                if g(Z) < ZC and g(Xx)**2+g(Y)**2 > 0.8: continue      # rim zone: xi^perp = O(z^3) is below the mesh error
                n += 1; tot += 1; wrong += bool(g(d) > 0)
            extra += n > 2
        res[nm] = (tot, extra, wrong)
    return res
def text(r): return "; ".join("%s zeros %d, layers with more than two %d, wrong direction %d" % ((k,) + v) for k, v in r.items())
def fails(r): return all(v[1] + v[2] > 0 for v in r.values())       # (Z) fails for alpha AND beta
