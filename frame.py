# Reduced (moving frame) form of the problem "g = f + v v, f flat, v timelike, vorticity W != 0", for a metric g known by its curvature tower at a point.
# State: boost b (3 numbers) of the base frame giving u, nu = |v|^2 > 0 (mu = 1 + nu, v = sqrt(nu) u^flat), vorticity W (3 numbers), sign of det S.
# B_ij = grad_j u_i = S_ij + eps_ijk W_k, l = D ln sqrt(mu), a = acceleration, R_abcd = g(R(c,d)b,a), E_ij = R_i0j0, H_pi = eps_pkj R_i0kj / 2, P_mn = eps eps R / 4.
# Level 0: cof S = 3 mu W W + (mu/nu) P.   Level 1: nine curl-S equations, affine in (l, a), of rank 3; they leave the two conditions (F).
# Level 2: e_k F = 0 (k = 1, 2, 3) with level 1 fixes (l, a).   Level 3: R_i0j0(f) = 0, curl of l, the g-evolution of B, e_0 F = 0: affine in (mudot, Wdot).
import numpy as np
I3 = np.eye(3); eps = np.zeros((3, 3, 3))
for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): eps[i, j, k] = 1; eps[i, k, j] = -1
ein = np.einsum; HH = 1e-30; TR = np.triu_indices(3)
def boost(b):
    g = np.sqrt(1 + b@b); L = np.zeros((4, 4)); L[0, 0] = g; L[0, 1:] = L[1:, 0] = b; L[1:, 1:] = I3 + np.outer(b, b)/(1 + g); return L
def ETAinv(K, L): return np.array([-1., 1, 1, 1])*(L@(np.array([-1., 1, 1, 1])*K))      # contravariant components in the boosted frame
def trans(T, L):
    for _ in range(T.ndim): T = np.tensordot(T, L, axes=(0, 1))
    return T
def cof(m): return ein('mij,nkr,ik,jr->mn', eps, eps, m, m, optimize=['einsum_path', (0, 2), (0, 2), (0, 1)])/2
def cross(l, S): return np.cross(l, S.T).T                 # (l x S)_pi = l x (S e_i)
class St:
    def __init__(s, T, nu, W, sg):
        s.T, s.nu, s.W, s.sg = T, nu, W, sg; mu = s.mu = 1 + nu; R = T[0]
        s.E = R[1:, 0, 1:, 0]; s.H = ein('pkj,ikj->pi', eps, R[1:, 0, 1:, 1:])/2; s.P = ein('mij,nkl,ijkl->mn', eps, eps, R[1:, 1:, 1:, 1:], optimize=['einsum_path', (0, 2), (0, 1)])/4
        N = s.N = 3*mu*np.outer(W, W) + mu/nu*s.P; d = N[0]@np.cross(N[1], N[2]); s.d = d; s.s = sg*np.sqrt(d); s.S = cof(N)/s.s; s.q = s.S@W; s.B = s.S + ein('ijk,k->ij', eps, W)
    def dT(s, n, k, vel):                                   # derivative along e_k of the frame components of T[n]; vel = grad_k u
        T = s.T[n]; X = np.zeros((4, 4), dtype=np.result_type(vel, float)); X[0, 1:] = X[1:, 0] = vel; out = s.T[n+1][k] + 0*vel[0]
        for p in range(T.ndim): out = out + np.moveaxis(np.tensordot(X, T, axes=(1, p)), 0, p)
        return out
    def dP(s, k, vel): return ein('mij,nkl,ijkl->mn', eps, eps, s.dT(0, k, vel)[1:, 1:, 1:, 1:], optimize=['einsum_path', (0, 2), (0, 1)])/4
    def prep(s): s.DP = np.array([s.dP(k, s.B[:, k-1]) for k in (1, 2, 3)]); return s
    def dW(s, l, a):                                        # D_k W_p [k][p]
        return ((-s.H + cross(l, s.S) - s.mu*(3*np.outer(s.W, l) - I3*(l@s.W)))/s.nu).T - 2*np.outer(a, s.W) + I3*(s.W@a)
    def dS(s, Nk): return ((Nk*s.S).sum()/2*s.S - s.S@Nk@s.S)/s.s
    def eqs(s, l, a):                                       # level 1
        W, nu, mu = s.W, s.nu, s.mu; d = s.dW(l, a); WW = np.outer(W, W)
        D = [s.dS(l[k]*(6*mu*WW - 2*mu/nu**2*s.P) + 3*mu*(np.outer(d[k], W) + np.outer(W, d[k])) + mu/nu*s.DP[k]) for k in range(3)]
        return ein('pkj,kji->pi', eps, np.array(D)) - (mu/nu*s.H - cross(l, s.S)/nu + mu/nu*(3*np.outer(W, l) - I3*(l@W)))
    def F(s):                                               # sym(S K0) is proportional to S on the plane orthogonal to q = S W
        z = np.zeros(3); G = s.S@s.eqs(z, z); r = np.array([.3, -.5, .8]); x1 = np.cross(s.q, r); x2 = np.cross(s.q, x1)
        f = (x1@G@x1, (x1@G@x2 + x2@G@x1)/2, x2@G@x2); e = (x1@s.S@x1, x1@s.S@x2, x2@s.S@x2); n = (s.q@s.q)**4*np.sqrt((s.S*s.S).sum())*(s.S*s.S).sum()**1.0
        return np.array([f[0]*e[1] - f[1]*e[0], f[0]*e[2] - f[2]*e[0], f[1]*e[2] - f[2]*e[1]])/n
    def move(s, k, vel, dnu, dW, h, nT):                    # state after a step h along e_k
        return St([s.T[n] + h*s.dT(n, k, vel) for n in range(nT)] + s.T[nT:nT+1], s.nu + h*dnu, s.W + h*dW, s.sg)
    def step(s, k, l, a, h, nT): return s.move(k, s.B[:, k-1], 2*s.mu*l[k-1], s.dW(l, a)[k-1], h, nT)
def rowscale(s): S2 = np.sqrt((s.S*s.S).sum()); return S2
def level2(s):                                              # (l, a) from level 1 + e_k F = 0, by least squares; residual vector
    s.prep(); c = rowscale(s)
    def g(y):
        l, a = y[:3], y[3:]; out = [s.eqs(l, a).ravel()/c**2]
        for k in (1, 2, 3): out.append(s.step(k, l, a, 1j*HH, 2).prep().F().imag/HH/c)
        return np.concatenate(out)
    f = g(np.zeros(6)); A = np.array([(g(v*c) - f) for v in np.eye(6)]).T; y = -np.linalg.pinv(A, rcond=1e-9)@f; s.sv = np.linalg.svd(A)[1]; s.l, s.a = y[:3]*c, y[3:]*c; return A@y + f
def level3(s, h=2e-5):                                      # needs T[0..3]
    l, a, W, S, nu, mu = s.l, s.a, s.W, s.S, s.nu, s.mu; c = rowscale(s); h = h/c; Dl, Da = np.zeros((3, 3)), np.zeros((3, 3)); Om = ein('ijk,k->ij', eps, W)
    for k in (1, 2, 3):
        X = []
        for sg in (1, -1): q = s.step(k, l, a, sg*h, 3); level2(q); X.append(q)
        Dl[k-1] = (X[0].l - X[1].l)/(2*h); Da[k-1] = (X[0].a - X[1].a)/(2*h)
    dP0 = s.dP(0, a)
    def g(y):
        md, Wd = y[0], y[1:]; Nd = 3*md*np.outer(W, W) + 3*mu*(np.outer(Wd, W) + np.outer(W, Wd)) - md/nu**2*s.P + mu/nu*dP0; Sd = s.dS(Nd)
        an = ein('pij,ij->p', eps, Dl) + W*md/mu
        sy = (Dl + Dl.T)/2 + np.outer(a, l) + np.outer(l, a) + np.outer(l, l) + nu/mu*(Sd + S@S - (Om@S - S@Om)) + S*md/(2*mu**2) - nu*(np.outer(W, W) - I3*(W@W)) + s.E
        ev = Da.T + np.outer(a, a) - s.B@s.B - s.E - Sd - ein('ijk,k->ij', eps, Wd)
        return np.concatenate([an/c**2, sy[TR]/c**2, ev.ravel()/c**2, s.move(0, a, md, Wd, 1j*HH, 2).prep().F().imag/HH/c])
    f = g(np.zeros(4)); A = np.array([g(v) - f for v in np.diag([c, c*c, c*c, c*c])]).T; y = -np.linalg.pinv(A, rcond=1e-9)@f; s.mud, s.Wd = y[0]*c, y[1:]*c*c; return A@y + f
def state(T, z, sg): L = boost(z[:3]); return St([trans(t, L) for t in T], z[3], z[4:7], sg)
