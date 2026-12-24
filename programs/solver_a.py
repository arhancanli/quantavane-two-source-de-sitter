"""Solver A.  Renormalised areas of extremal spacelike discs in AdS4 whose boundary curve may have corners.  No expansion.
Chart: x = p + e^s cos(psi) e(th),  z = e^s sin(psi),  t = tp + e^s tau  on the half sphere (psi = height angle, 0 = boundary).
Area density (cos psi/sin^2 psi) sqrt D,  D = 1+|P|^2-|q|^2-(P x q)^2,  P = grad s, q = grad tau + tau grad s.
Tensor grid of polynomial elements of degree k, graded to the corners; the first layer in psi has no linear term.
Newton with the exact Hessian; elimination strip by strip.  Corner logarithms: physical weight W = prod step(|X-corner|^2), the same for all surfaces.
    F_W = int dth { int dpsi cos/sin^2 [W sqrt D - W0 sqrt D0] - W0 sqrt D0 }     (circle without corners: -2 pi)
"""
import numpy as np
from numpy.polynomial import legendre as Le

def gll(k):
    x = np.concatenate([[-1.0], np.sort(np.real(Le.legroots(Le.legder(np.eye(k + 1)[k])))), [1.0]]) if k > 1 else np.array([-1.0, 1.0])
    return (x + 1) / 2

def lag(nodes, x, powers):
    V = nodes[:, None] ** powers[None, :]
    C = np.linalg.inv(V)
    P = x[:, None] ** powers[None, :]
    dP = powers[None, :] * x[:, None] ** np.maximum(powers - 1, 0)[None, :]
    return P @ C, dP @ C

def step(u):
    u = np.clip(u, 0, 1)
    return u ** 4 * (35 - 84 * u + 70 * u ** 2 - 20 * u ** 3)

class Mesh:
    def __init__(self, thb, psb, k, nq=None):
        self.k, self.thb, self.psb = k, np.asarray(thb), np.asarray(psb)
        nq = nq or k + 2
        g, w = np.polynomial.legendre.leggauss(nq); g, w = (g + 1) / 2, w / 2
        nod = gll(k); self.nod = nod
        self.J = np.diff(self.thb); self.ne = len(self.J)
        self.Bt, self.dBt = lag(nod, g, np.arange(k + 1.0))
        self.thq = self.thb[:-1, None] + self.J[:, None] * g; self.wt = self.J[:, None] * w
        self.thn = (self.thb[:-1, None] + self.J[:, None] * nod[:-1]).ravel()           # all lines, periodic
        self.nl = len(self.thn)
        nod1 = gll(k - 1); pw1 = np.concatenate([[0.0], np.arange(2.0, k + 1)])
        self.ps, off = [], 0
        for e, (a, b) in enumerate(zip(self.psb[:-1], self.psb[1:])):
            h = b - a
            B, dB = lag(nod1, g, pw1) if e == 0 else lag(nod, g, np.arange(k + 1.0))
            psi = a + h * g; n = B.shape[1]
            self.ps.append(dict(B=B, dB=dB / h, psi=psi, w=h * w, dof=off + np.arange(n), c=np.cos(psi), s=np.sin(psi)))
            off += n - 1
        self.M = off                                     # psi nodes 0..M, 0 = boundary, M = pole
        self.psn = np.concatenate([[0.0]] + [(a + (b - a) * (nod1 if e == 0 else nod))[1:] for e, (a, b) in enumerate(zip(self.psb[:-1], self.psb[1:]))])
        idx = np.arange(self.ne)[:, None] * k + np.arange(k + 1)
        self.line = idx % self.nl

    def fields(self, U, e):
        """U[2, lines, M+1]; returns tau, P1, P2, r1, r2, s at the quadrature points of layer e, shape (ne, qt, qp)"""
        E = self.ps[e]; u = U[:, self.line][..., E["dof"]]                              # 2, ne, i, j
        a = np.einsum("qi,feij->feqj", self.Bt, u); da = np.einsum("qi,feij->feqj", self.dBt, u) / self.J[None, :, None, None]
        val, d1, d2 = a @ E["B"].T, a @ E["dB"].T, da @ E["B"].T / E["c"]
        return val[1], d1[0], d2[0], d1[1], d2[1], val[0]

def density(ta, p1, p2, r1, r2, hess=True):
    q1, q2 = r1 + ta * p1, r2 + ta * p2
    k = p1 * q2 - p2 * q1
    D = 1 + p1 * p1 + p2 * p2 - q1 * q1 - q2 * q2 - k * k
    if not hess: return D
    f = np.sqrt(D)
    g = np.stack([p1 - k * q2, p2 + k * q1, -q1 + k * p2, -q2 - k * p1]) / f              # gradient in (p1,p2,q1,q2)
    kw = np.stack([q2, -q1, -p2, p1])
    H = -kw[:, None] * kw[None]
    for i, x in enumerate((1, 1, -1, -1)): H[i, i] += x
    H[0, 3] -= k; H[3, 0] -= k; H[1, 2] += k; H[2, 1] += k
    H = H / f - g[:, None] * g[None] / f
    # chain rule to v = (tau, p1, p2, r1, r2)
    z, o = np.zeros_like(ta), np.ones_like(ta)
    J = np.stack([np.stack([z, o, z, z, z]), np.stack([z, z, o, z, z]), np.stack([p1, ta, z, o, z]), np.stack([p2, z, ta, z, o])])
    gv = np.einsum("w...,wv...->v...", g, J)
    Hv = np.einsum("wa...,wx...,xb...->ab...", J, H, J, optimize=True)
    Hv[0, 1] += g[2]; Hv[1, 0] += g[2]; Hv[0, 2] += g[3]; Hv[2, 0] += g[3]
    return D, f, gv, Hv

def assemble(m, U, zero=False):
    """strip matrices and residuals. local dof order in a strip: (i, field, j)"""
    k, M, ne = m.k, m.M, m.ne; n1 = k + 1
    K = np.zeros((ne, n1, 2, M + 1, n1, 2, M + 1)); R = np.zeros((ne, n1, 2, M + 1)); least = np.inf
    for e, E in enumerate(m.ps):
        ta, p1, p2, r1, r2, s = m.fields(U * 0 if zero else U, e)
        D = density(ta, p1, p2, r1, r2, False); least = min(least, D.min())
        if D.min() <= 0: return None, None, least
        D, f, g, H = density(ta, p1, p2, r1, r2)
        if zero:
            v = np.stack(m.fields(U, e)[:5]); g = np.einsum("ab...,b...->a...", H, v)
        w = m.wt[:, :, None] * (E["w"] * E["c"] / E["s"] ** 2)
        nq = w.shape[1] * w.shape[2]; nj = len(E["dof"]); nd = n1 * nj
        A0 = np.einsum("qi,rj->qrij", m.Bt, E["B"]).reshape(nq, nd)
        A1 = np.einsum("qi,rj->qrij", m.Bt, E["dB"]).reshape(nq, nd)
        A2 = np.einsum("qi,rj->qrij", m.dBt, E["B"] / E["c"][:, None]).reshape(nq, nd)
        g = (g * w).reshape(5, ne, nq); H = (H * w).reshape(5, 5, ne, nq); Ji = 1 / m.J
        maps = {0: ((A1, 0, 1), (A2, 1, 2)), 1: ((A0, 0, 0), (A1, 0, 3), (A2, 1, 4))}
        for f1 in (0, 1):
            r = sum(g[v] @ A * (Ji[:, None] if j else 1) for A, j, v in maps[f1])
            R[:, :, f1, E["dof"][0]:E["dof"][-1] + 1] += r.reshape(ne, n1, nj)
            for f2 in (0, 1):
                T = 0
                for A, j, v in maps[f1]:
                    for B, l, x in maps[f2]:
                        T = T + (A.T[None] * (H[v, x] * (Ji[:, None] ** (j + l)))[:, None, :]) @ B
                T = T.reshape(ne, n1, nj, n1, nj)
                K[:, :, f1, E["dof"][0]:E["dof"][-1] + 1, :, f2, E["dof"][0]:E["dof"][-1] + 1] += T
    return K, R, least

def solve_step(m, K, R):
    """solves K d = -R for the inner dofs (psi nodes 1..M-1 on every line, one pole value per field), cyclic in the lines"""
    k, M, ne = m.k, m.M, m.ne; n1, nj = k + 1, M - 1; L = 2 * nj
    Kf = K[:, :, :, 1:M, :, :, 1:M].reshape(ne, n1 * L, n1 * L)
    Rf = R[:, :, :, 1:M].reshape(ne, n1 * L)
    Kp = K[:, :, :, 1:M, :, :, M].sum(4).reshape(ne, n1 * L, 2)                            # coupling to the pole
    Kpp = K[:, :, :, M, :, :, M].sum((0, 1, 3)); Rp = R[:, :, :, M].sum((0, 1))
    I = np.arange(L, k * L); B = np.concatenate([np.arange(L), np.arange(k * L, n1 * L)])
    KII = Kf[:, I][:, :, I]; KIB = Kf[:, I][:, :, B]
    rhs = np.concatenate([KIB, Kp[:, I], Rf[:, I, None]], 2)
    X = np.linalg.solve(KII, rhs)
    KBI = np.swapaxes(KIB, 1, 2)
    S = Kf[:, B][:, :, B] - KBI @ X[:, :, :2 * L]
    Sp = Kp[:, B] - KBI @ X[:, :, 2 * L:2 * L + 2]
    Sr = Rf[:, B] - (KBI @ X[:, :, -1:])[:, :, 0]
    KpI = np.swapaxes(Kp[:, I], 1, 2)
    Kpp = Kpp - (KpI @ X[:, :, 2 * L:2 * L + 2]).sum(0); Rp = Rp - (KpI @ X[:, :, -1:]).sum(0)[:, 0]
    # reduced system on lines 0..ne-1; line 0 and the pole form the border
    Dg = np.array([S[e, :L, :L] + S[e - 1, L:, L:] for e in range(ne)]); Up = S[:, :L, L:]          # Up[e]: line e -> e+1
    rh = np.array([Sr[e, :L] + Sr[e - 1, L:] for e in range(ne)]); Pp = np.array([Sp[e, :L] + Sp[e - 1, L:] for e in range(ne)])
    nb = L + 2
    G = np.zeros((nb, nb)); gr = np.zeros(nb)
    G[:L, :L] = Dg[0]; G[:L, L:] = Pp[0]; G[L:, :L] = Pp[0].T; G[L:, L:] = Kpp; gr[:L] = rh[0]; gr[L:] = Rp
    C = np.zeros((ne, L, nb + 1)); C[:, :, L:L + 2] = Pp; C[:, :, -1] = rh                 # border columns + rhs for lines 1..ne-1
    if ne == 2:
        C[1, :, :L] = Up[0].T + Up[1]
    else:
        C[1, :, :L] += Up[0].T; C[ne - 1, :, :L] += Up[ne - 1]
    DD, Y = [None] * ne, [None] * ne
    Bd = C[:, :, :nb].copy()
    for e in range(1, ne):
        Z = np.linalg.solve(Dg[e], np.concatenate([Up[e] if e < ne - 1 else np.zeros((L, 0)), C[e]], 1))
        nu = Up[e].shape[1] if e < ne - 1 else 0
        Y[e] = (Z[:, :nu], Z[:, nu:])
        G -= C[e][:, :nb].T @ Z[:, nu:nu + nb]; gr -= C[e][:, :nb].T @ Z[:, -1]
        if e < ne - 1:
            Dg[e + 1] = Dg[e + 1] - Up[e].T @ Z[:, :nu]
            C[e + 1] = C[e + 1] - Up[e].T @ Z[:, nu:]
    xb = np.linalg.solve(G, -gr)
    x = np.zeros((ne + 1, L)); x[0] = xb[:L]; x[ne] = xb[:L]
    for e in range(ne - 1, 0, -1):
        x[e] = -Y[e][1][:, -1] - Y[e][1][:, :nb] @ xb - (Y[e][0] @ x[e + 1] if e < ne - 1 else 0)
    xB = np.concatenate([x[:-1], x[1:]], 1)
    xI = -X[:, :, -1] - np.einsum("eij,ej->ei", X[:, :, :2 * L], xB) - X[:, :, 2 * L:2 * L + 2] @ xb[L:]
    d = np.zeros((2, m.nl, M + 1))
    full = np.concatenate([x[:-1], xI], 1).reshape(ne, k, 2, nj)
    d[:, :, 1:M] = np.moveaxis(full, 2, 0).reshape(2, m.nl, nj)
    d[:, :, M] = xb[L:, None]
    return d

def solve(m, s0, t0, U=None, tol=1e-10, maxit=25, verbose=False):
    """extremal surface for the boundary data at the lines of the mesh.  U = start (its boundary values are replaced)"""
    if U is None:
        U = np.zeros((2, m.nl, m.M + 1)); U[0, :, 0], U[1, :, 0] = s0, t0
        K, R, _ = assemble(m, U, zero=True)
        U = U + solve_step(m, K, R)
    else:                                                                                   # shift by the linear lift of the change of the data
        dU = np.zeros_like(U); dU[0, :, 0], dU[1, :, 0] = s0 - U[0, :, 0], t0 - U[1, :, 0]
        K, R, least = assemble(m, U)
        if K is None: return U, dict(ok=False, why="D<=0 at the start", least=least, it=0)
        loc = dU[:, m.line]                                                                 # 2, ne, i, j
        n = np.einsum("eifjxgy,gexy->eifj", K, loc, optimize=True)
        U = U + dU + solve_step(m, K, R + n)
    old = np.inf; info = "maxit"
    for it in range(maxit):
        K, R, least = assemble(m, U)
        if K is None: return U, dict(ok=False, why="D<=0", least=least, it=it)
        d = solve_step(m, K, R); size = abs(d).max()
        if verbose: print("   it %d step %.2e least D %.3f" % (it, size, least))
        lam = 1.0
        while True:
            V = U + lam * d; good = min(density(*m.fields(V, e)[:5], False).min() for e in range(len(m.ps)))
            if good > 0.2 * least or lam < 1e-3: break
            lam /= 2
        if good <= 0: return U, dict(ok=False, why="D<=0", least=good, it=it)
        U = V
        if size < tol: return U, dict(ok=True, least=good, it=it, step=size)
        if it > 6 and size > 1e3: break
    return U, dict(ok=size < 1e-7, why=info, least=least, it=it, step=size)

def area(m, U, frame, corners, deltas, ratio=6.0, nq=12):
    """list of F_W, one for every inner radius in deltas (outer radius = ratio * delta); deltas = [None]: no weight"""
    m = Mesh(m.thb, m.psb, m.k, nq)                                                          # more points: the weight is not smooth at the grid scale
    p = np.asarray(frame); th = m.thq
    Bd = m.Bt; u0 = U[:, m.line][..., 0]
    val = np.einsum("qi,fei->feq", Bd, u0); der = np.einsum("qi,fei->feq", m.dBt, u0) / m.J[None, :, None]
    s0, t0 = val; p2 = der[0]; q2 = der[1] + t0 * p2; f0 = np.sqrt(1 + p2 ** 2 - q2 ** 2)
    def weight(s, tau, psi, de):
        r = np.exp(s); W = 1.0
        if de is None: return np.ones_like(s)
        X = np.stack([p[0] + r * np.cos(psi) * CT, p[1] + r * np.cos(psi) * ST, p[2] + r * tau, r * np.sin(psi)])
        for c in corners:
            d2 = (X[0] - c[0]) ** 2 + (X[1] - c[1]) ** 2 - (X[2] - c[2]) ** 2 + X[3] ** 2
            W = W * step(np.log(np.maximum(d2, 1e-300) / de ** 2) / (2 * np.log(ratio)))
        return W
    out = []
    F = [m.fields(U, e) for e in range(len(m.ps))]
    for de in deltas:
        CT, ST = np.cos(th), np.sin(th)
        W0 = weight(s0, t0, 0 * s0, de); tot = -(m.wt * W0 * f0).sum()
        CT, ST = CT[:, :, None], ST[:, :, None]
        for E, (ta, p1, p2, r1, r2, s) in zip(m.ps, F):
            f = np.sqrt(density(ta, p1, p2, r1, r2, False))
            W = weight(s, ta, E["psi"] + 0 * s, de)
            tot += (m.wt[:, :, None] * E["w"] * E["c"] / E["s"] ** 2 * (W * f - (W0 * f0)[:, :, None])).sum()
        out.append(tot)
    return np.array(out)

# ------------------------------------------------------------------------------------------------ boundary curves
def locate(X, p, thetas, lam, th):
    """parameters of the points of the curve X(lam) seen from p under the angles thetas; th = unwrapped angles at the samples lam"""
    j = np.clip(np.searchsorted(th, thetas) - 1, 0, len(lam) - 2)
    a, b, ta = lam[j].copy(), lam[j + 1].copy(), th[j]
    for _ in range(60):
        c = (a + b) / 2; Y = X(c); an = np.arctan2(Y[1] - p[1], Y[0] - p[0]); an = ta + (an - ta + np.pi) % (2 * np.pi) - np.pi
        lo = an < thetas; a = np.where(lo, c, a); b = np.where(lo, b, c)
    return (a + b) / 2

def grade(L, q, both, n=1):
    """break points in [0,1]: geometric with factor q to the marked ends (both = (left, right)), L layers; with n > 1 no step longer than 1/(2n)"""
    b = grade1(L, q, both, n)
    if n > 1: b = np.concatenate([np.linspace(x, y, int(np.ceil((y - x) * 2 * n - 1e-9)) + 1)[:-1] if y - x > 0.5 / n else [x] for x, y in zip(b[:-1], b[1:])] + [[1.0]])
    return b

def grade1(L, q, both, n=1):
    g = 0.5 * q ** np.arange(L, 0, -1.0)
    le = np.concatenate([[0], g]) if both[0] else np.linspace(0, 0.5, n + 1)[:-1]
    ri = 1 - (np.concatenate([[0], g]) if both[1] else np.linspace(0, 0.5, n + 1)[:-1])[::-1]
    return np.concatenate([le, [0.5], ri])

def region(segments, p, L, q, k, npsi=None, qpsi=None, n=1, period=2 * np.pi, psmin=None):
    """segments = list of (function X(lam) -> 3 arrays, graded ends (bool, bool)), in the order of growing angle around p. Returns mesh, s0, t0, monotone flag"""
    p = np.asarray(p, float); brk, data, base = [], [], None
    g = 0.5 * np.geomspace(1e-9, 1, 400); lam = np.concatenate([[0], g, 1 - g[::-1][1:], [1]])
    for X, ends in segments:
        Y = X(lam); an = np.unwrap(np.arctan2(Y[1] - p[1], Y[0] - p[0]))
        if base is None: base = an[0]
        an = an + 2 * np.pi * np.round((base - an[0]) / (2 * np.pi)); base = an[-1]
        if not (np.diff(an) > 0).all(): return None
        lb = grade(L, q, ends, n); Yb = X(lb); ab = np.arctan2(Yb[1] - p[1], Yb[0] - p[0]); ref = np.interp(lb, lam, an)
        ab = ref + (ab - ref + np.pi) % (2 * np.pi) - np.pi
        brk.append(ab); data.append((X, lam, an))
    thb = np.concatenate([brk[0]] + [b[1:] for b in brk[1:]])
    if abs(thb[-1] - thb[0] - period) > 1e-9: return None
    psmin = psmin or 0.5 * q ** L; qpsi = qpsi or q
    npsi = npsi or int(np.ceil(np.log(psmin / (np.pi / 2)) / np.log(qpsi)))
    psb = np.concatenate([[0], np.pi / 2 * (psmin / (np.pi / 2)) ** (np.arange(npsi, -1, -1.0) / npsi)])
    m = Mesh(thb, psb, k)
    x = np.zeros((3, m.nl)); e = 0
    for (X, lam, an), ab in zip(data, brk):
        ii = slice(e * k, (e + len(ab) - 1) * k); x[:, ii] = X(locate(X, p, m.thn[ii], lam, an)); e += len(ab) - 1
    r = np.hypot(x[0] - p[0], x[1] - p[1])
    return m, np.log(r), (x[2] - p[2]) / r
