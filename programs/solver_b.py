"""Solver B (separately written; shares no formula with solver A).  Curved triangles with six nodes in Poincare coordinates (x, y, t, z), surface cut at z = eps.
Unknown per node: scale sigma (point = p + e^sigma n, n fixed direction with n_z > 0) and time t.  Area density sqrt(E G - F^2)/z^2, sparse Newton.
Renormalised area from first derivatives only.  With b = -ln z an extremal surface has  Lap b = 1 + |grad b normal|^2, so
    F_W = int W dA - oint W ds / eps  =  - int [ W |grad b normal|^2 + grad W . grad b ] dA .
"""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
ETA = np.array([1.0, 1.0, -1.0, 1.0])
# Dunavant rule with 12 points, degree 6
def rule():
    P = []
    for w, a in ((0.116786275726379, 0.249286745170910), (0.050844906370207, 0.063089014491502)):
        b = 1 - 2 * a; P += [(w, a, a), (w, a, b), (w, b, a)]
    w, a, b = 0.082851075618374, 0.053145049844817, 0.310352451033784; c = 1 - a - b
    P += [(w, x, y) for x, y in ((a, b), (b, a), (a, c), (c, a), (b, c), (c, b))]
    P = np.array(P); return P[:, 0] / 2, P[:, 1], P[:, 2]
WQ, XQ, YQ = rule()
def shape(x, y):
    l = 1 - x - y
    N = np.stack([l * (2 * l - 1), x * (2 * x - 1), y * (2 * y - 1), 4 * x * l, 4 * x * y, 4 * y * l], 1)
    Nx = np.stack([1 - 4 * l, 4 * x - 1, 0 * x, 4 * (l - x), 4 * y, -4 * y], 1)
    Ny = np.stack([1 - 4 * l, 0 * x, 4 * y - 1, -4 * x, 4 * x, 4 * (l - y)], 1)
    return N, Nx, Ny
N0, N1, N2 = shape(XQ, YQ)

class SurfB:
    def __init__(self, curve, p, eps, npsi):
        """curve = (3, 2 n) array: points of the closed boundary curve in the order of the angle seen from p, corners at even places; npsi = pairs of layers"""
        self.p = p = np.asarray(p, float); self.eps = eps; nt = curve.shape[1]; J = 2 * npsi; self.nt, self.J = nt, J
        d = curve[:2] - p[:2, None]; r = np.hypot(*d); e = d / r; a0 = np.arctan2(eps, r)
        j = np.arange(J + 1) / J; psi = a0[None] ** (1 - j[:, None]) * (np.pi / 2) ** j[:, None]           # geometric in psi
        self.idx = lambda j, i: np.where(np.asarray(j) == J, J * nt, np.asarray(j) * nt + np.asarray(i) % nt)
        self.n = np.concatenate([np.stack([np.cos(psi[:J]) * e[0], np.cos(psi[:J]) * e[1], 0 * psi[:J], np.sin(psi[:J])]).reshape(4, -1), np.array([[0], [0], [0], [1.0]])], 1)
        self.nn = J * nt + 1
        rad = np.hypot(r, eps); w = np.sin(psi[:J])
        self.sig = np.concatenate([(np.log(rad)[None] * (1 - w) + w * np.log(rad).mean()).ravel(), [np.log(rad).mean()]])
        self.t = np.concatenate([(curve[2][None] * (1 - w) + w * p[2]).ravel(), [p[2]]])
        T = []
        jj, ii = np.meshgrid(np.arange(0, J, 2), np.arange(0, nt, 2), indexing="ij"); jj, ii = jj.ravel(), ii.ravel(); f = self.idx
        T.append(np.stack([f(jj, ii), f(jj, ii + 2), f(jj + 2, ii), f(jj, ii + 1), f(jj + 1, np.where(jj + 2 == J, ii + 2, ii + 1)), f(jj + 1, ii)], 1))   # last layer: triangles to the pole
        g = jj + 2 < J; jj, ii = jj[g], ii[g]
        T.append(np.stack([f(jj + 2, ii + 2), f(jj + 2, ii), f(jj, ii + 2), f(jj + 2, ii + 1), f(jj + 1, ii + 1), f(jj + 1, ii + 2)], 1))
        self.T = np.concatenate(T); self.free = np.intersect1d(np.arange(nt, self.nn), self.T)
    def points(self):
        V = np.exp(self.sig) * self.n; X = V + np.array([self.p[0], self.p[1], 0, 0])[:, None]; X[2] = self.t
        return X, V
    def geometry(self, X):
        Y = X[:, self.T]                                                                 # 4, ne, 6
        P, A, B = Y @ N0.T, Y @ N1.T, Y @ N2.T; h = ETA[:, None, None]
        E, F, G = (h * A * A).sum(0), (h * A * B).sum(0), (h * B * B).sum(0)
        return P, A, B, E, F, G
    def newton(self):
        X, V = self.points(); P, A, B, E, F, G = self.geometry(X); D = E * G - F * F
        if D.min() <= 0: return None
        S = np.sqrt(D); z = P[3]; w = WQ / z ** 2; h = ETA[:, None, None]; ne, nq = z.shape
        a, b = h * A, h * B                                                              # lowered
        gA, gB = (G * a - F * b) / S, (E * b - F * a) / S                                 # dS/dA, dS/dB
        R = (w * gA) @ N1 + (w * gB) @ N2; R[3] += (-2 * w * S / z) @ N0
        # second derivatives of S
        I = np.diag(ETA)[:, :, None, None]; ou = lambda u, v: u[:, None] * v[None]
        HAA = (G * I - ou(b, b)) / S - ou(gA, gA) / S; HBB = (E * I - ou(a, a)) / S - ou(gB, gB) / S
        HAB = (2 * ou(a, b) - ou(b, a) - F * I) / S - ou(gA, gB) / S                      # d2S/dA_i dB_j
        q = lambda H, M, L: np.einsum("ijeq,qa,qb->eiajb", H * w, M, L, optimize=True)
        K = q(HAA, N1, N1) + q(HBB, N2, N2); T = q(HAB, N1, N2); K += T + np.transpose(T, (0, 3, 4, 1, 2))
        c = np.einsum("ieq,qa,qb->eiab", -2 * w / z * gA, N1, N0) + np.einsum("ieq,qa,qb->eiab", -2 * w / z * gB, N2, N0)
        K[:, :, :, 3, :] += c; K[:, 3, :, :, :] += np.transpose(c, (0, 3, 1, 2))
        K[:, 3, :, 3, :] += np.einsum("eq,qa,qb->eab", 6 * w * S / z ** 2, N0, N0)
        # chain rule to (sigma, t)
        v = V[:, self.T]; Jm = np.zeros((2, 4, ne, 6)); Jm[0, [0, 1, 3]] = v[[0, 1, 3]]; Jm[1, 2] = 1
        r = np.einsum("fiea,iea->fea", Jm, R); k = np.einsum("fiea,eiajb,gjeb->efagb", Jm, K, Jm, optimize=True)
        k[:, 0, range(6), 0, range(6)] += (v[[0, 1, 3]] * R[[0, 1, 3]]).sum(0)
        dof = np.concatenate([self.T, self.T + self.nn], 1); M = sp.coo_matrix((k.reshape(ne, 12, 12).ravel(), (np.repeat(dof, 12, 1).ravel(), np.tile(dof, (1, 12)).ravel())), shape=(2 * self.nn,) * 2).tocsc()
        rr = np.bincount(dof.ravel(), np.concatenate([r[0], r[1]], 1).ravel(), 2 * self.nn)
        fr = np.concatenate([self.free, self.free + self.nn])
        d = np.zeros(2 * self.nn); d[fr] = -sl.splu(M[fr][:, fr], permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.01, options=dict(SymmetricMode=True)).solve(rr[fr])
        return d[:self.nn], d[self.nn:], D.min()
    def solve(self, tol=1e-9, maxit=40, verbose=False):
        for it in range(maxit):
            r = self.newton()
            if r is None: return False
            size = max(abs(r[0]).max(), abs(r[1]).max()); lam = min(1.0, 0.5 / size); s, t = self.sig, self.t
            while lam > 1e-4:
                self.sig, self.t = s + lam * r[0], t + lam * r[1]; g = self.geometry(self.points()[0])
                if (g[3] * g[5] - g[4] ** 2).min() > 0.1 * r[2]: break
                lam /= 2
            if verbose: print("   B it %d step %.2e lam %.3f" % (it, size, lam), flush=True)
            if size < tol: return True
        return size < 1e-7
    def area(self, corners, deltas, ratio=6.0):
        X, _ = self.points(); P, A, B, E, F, G = self.geometry(X); D = E * G - F * F; S = np.sqrt(D); z = P[3]; out = []
        inner = lambda u1, u2, v1, v2: (G * u1 * v1 - F * (u1 * v2 + u2 * v1) + E * u2 * v2) / D * z ** 2      # inverse metric of the surface
        b1, b2 = -A[3] / z, -B[3] / z; T2 = inner(b1, b2, b1, b2)                                              # |grad b tangent|^2, |grad b| = 1
        for de in deltas:
            W, W1, W2 = 1.0 + 0 * z, 0 * z, 0 * z
            if de is not None:
                for c in corners:
                    y = P - np.array([c[0], c[1], c[2], 0.0])[:, None, None]; d2 = (ETA[:, None, None] * y * y).sum(0)
                    u = np.clip(np.log(np.maximum(d2, 1e-300) / de ** 2) / (2 * np.log(ratio)), 0, 1)
                    w = u ** 4 * (35 - 84 * u + 70 * u ** 2 - 20 * u ** 3); dw = 140 * u ** 3 * (1 - u) ** 3 / (2 * np.log(ratio)) / d2
                    g1, g2 = dw * 2 * (ETA[:, None, None] * y * A).sum(0), dw * 2 * (ETA[:, None, None] * y * B).sum(0)
                    W1, W2, W = W1 * w + W * g1, W2 * w + W * g2, W * w
            out.append(-(WQ * S / z ** 2 * (W * (1 - T2) + inner(W1, W2, b1, b2))).sum())
        return np.array(out)
