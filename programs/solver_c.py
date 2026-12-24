"""Solver C.  Sector of angle theta (without O) for edges r = l, azimuth A(l), time T(l), 0 <= l <= 1, O = outside of the unit circle at t = 0.
The profile is put into the chart, not into the boundary data:
  xh = p + e^s cos(psi) e(th),  z = e^s sin(psi),  l = sqrt(|xh|^2+z^2),   x = Rot(A(l)) xh,   t = Te(l,z) + e^s tau,   Te(l,z) = sum_j w_j T(l + kap s_j z).
So tau = 0 and s = (straight half disc) on the boundary for every profile and twist, the boundary curve is exact and spacelike when |T'| < 1, and no star shape of the twisted region is needed.
G'(theta) = flux of the rotation Killing field through a curve of the surface from O's edge to the common point (Noether); one surface, no difference, no corner weight."""
import numpy as np, time, sys
from solver_a import Mesh, solve_step, assemble as assemble0, step, grade1, lag
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
I, J = np.triu_indices(6); PK = np.zeros((6, 6), int); PK[I, J] = np.arange(21); PK[J, I] = np.arange(21)
class Jet:
    """value, gradient (6) and Hessian (21) in (s, tau, s_psi, s_th/cos, tau_psi, tau_th/cos)"""
    __slots__ = ("v", "g", "h"); __array_priority__ = 100
    def __init__(a, v, g, h): a.v, a.g, a.h = v, g, h
    def __add__(a, b): return Jet(a.v + b.v, a.g + b.g, a.h + b.h) if isinstance(b, Jet) else Jet(a.v + b, a.g, a.h)
    __radd__ = __add__
    def __neg__(a): return Jet(-a.v, -a.g, -a.h)
    def __sub__(a, b): return a + (-b)
    def __rsub__(a, b): return (-a) + b
    def __mul__(a, b):
        if not isinstance(b, Jet): return Jet(a.v * b, a.g * b, a.h * b)
        return Jet(a.v * b.v, a.v * b.g + b.v * a.g, a.v * b.h + b.v * a.h + a.g[I] * b.g[J] + a.g[J] * b.g[I])
    __rmul__ = __mul__
def fun(a, f0, f1=None, f2=None):
    """f(a) from the values f, f', f'' at a"""
    return Jet(f0, f1 * a.g, f1 * a.h + f2 * a.g[I] * a.g[J]) if isinstance(a, Jet) else f0
val = lambda a: a.v if isinstance(a, Jet) else a
def jexp(a, c=1.0): e = np.exp(c * val(a)); return fun(a, e, c * e, c * c * e)
def jsqrt(a): r = np.sqrt(val(a)); return fun(a, r, 0.5 / r, -0.25 / (r * val(a)))
def jinv(a): r = 1 / val(a); return fun(a, r, -r * r, 2 * r ** 3)
KS, KW = np.polynomial.legendre.leggauss(6); KW = KW / 2; KAP = 0.9
def core(pr, p, v, psi, cth, sth, full=False):
    """D = determinant of the induced metric / (e^4s cos^2 psi) in Minkowski units (area density = cos/sin^2 sqrt D); v = 6 arrays or jets"""
    s, ta, s1, s2, t1, t2 = v; cp, sp = np.cos(psi), np.sin(psi); n = cp * cth, cp * sth
    dn = ((-sp * cth, -sp * sth, cp), (-sth, cth, 0.0)); Ei = jexp(s, -1.0); E = jexp(s)
    X, Y = Ei * p[0] + n[0], Ei * p[1] + n[1]; lam = jsqrt(X * X + Y * Y + sp * sp); li = jinv(lam); l = E * lam
    h = [(d * n[0] + e[0], d * n[1] + e[1], d * sp + e[2]) for d, e in ((s1, dn[0]), (s2, dn[1]))]
    dl = [(X * a[0] + Y * a[1] + a[2] * sp) * li for a in h]
    dt = [d * ta + e for d, e in ((s1, t1), (s2, t2))]
    if pr.T:
        T0 = T1 = 0.0
        for w, k in zip(KW, KS):
            a = l + E * (KAP * k * sp); f = fun(a, *pr.T(val(a), 1)); T0 = f * w + T0; T1 = f * (w * KAP * k) + T1
        dt = [b + T0 * d + T1 * a[2] for b, d, a in zip(dt, dl, h)]
    dx, dy = [a[0] for a in h], [a[1] for a in h]
    if pr.A:
        AE = fun(l, *pr.A(val(l), 1)) * E; om = [AE * d for d in dl]; dx = [a - o * Y for a, o in zip(dx, om)]; dy = [a + o * X for a, o in zip(dy, om)]
    G = lambda a, b: dx[a] * dx[b] + dy[a] * dy[b] + h[a][2] * h[b][2] - dt[a] * dt[b]
    G11, G12, G22 = G(0, 0), G(0, 1), G(1, 1); D = G11 * G22 - G12 * G12
    if not full: return D
    K1, K2 = X * dy[0] - Y * dx[0], X * dy[1] - Y * dx[1]                                # rotation field times the two tangent vectors
    te = sum(w * pr.T(l + E * (KAP * k * sp), 0) for w, k in zip(KW, KS)) if pr.T else 0.0
    return D, (G11 * K2 - G12 * K1) / np.sqrt(D), dict(x=E * X, y=E * Y, z=E * sp, t=te + E * ta, l=l)

MAPS = {0: ((0, 0, 0), (1, 0, 2), (2, 1, 3)), 1: ((0, 0, 1), (1, 0, 4), (2, 1, 5))}
def assemble(m, U, pr, p):
    k, M, ne = m.k, m.M, m.ne; n1 = k + 1; K = np.zeros((ne, n1, 2, M + 1, n1, 2, M + 1)); R = np.zeros((ne, n1, 2, M + 1)); least = np.inf
    cth, sth = np.cos(m.thq)[:, :, None], np.sin(m.thq)[:, :, None]; eye = np.eye(6)
    for e, E in enumerate(m.ps):
        ta, p1, p2, r1, r2, s = m.fields(U, e); sh = s.shape
        v = [Jet(q, np.broadcast_to(eye[i][:, None, None, None], (6,) + sh), np.zeros((21, 1, 1, 1))) for i, q in enumerate((s, ta, p1, p2, r1, r2))]
        D = core(pr, p, v, E["psi"], cth, sth); least = min(least, D.v.min())
        if not D.v.min() > 0: return None, None, least
        L = jsqrt(D); w = m.wt[:, :, None] * (E["w"] * E["c"] / E["s"] ** 2); nq = w.shape[1] * w.shape[2]; nj = len(E["dof"]); nd = n1 * nj; Ji = 1 / m.J
        A = [np.einsum("qi,rj->qrij", a, b).reshape(nq, nd) for a, b in ((m.Bt, E["B"]), (m.Bt, E["dB"]), (m.dBt, E["B"] / E["c"][:, None]))]
        g = (L.g * w).reshape(6, ne, nq); H = (L.h * w).reshape(21, ne, nq); d0, d1 = E["dof"][0], E["dof"][-1] + 1
        for f1 in (0, 1):
            R[:, :, f1, d0:d1] += sum(g[x] @ A[a] * (Ji[:, None] if j else 1) for a, j, x in MAPS[f1]).reshape(ne, n1, nj)
            for f2 in range(f1, 2):
                T = 0
                for a, j, x in MAPS[f1]:
                    S = 0
                    for b, i, y in MAPS[f2]: S = S + (H[PK[x, y]] * (Ji[:, None] ** (i + j)))[:, :, None] * A[b][None]
                    T = T + A[a].T[None] @ S
                T = T.reshape(ne, n1, nj, n1, nj); K[:, :, f1, d0:d1, :, f2, d0:d1] += T
                if f2 > f1: K[:, :, f2, d0:d1, :, f1, d0:d1] += np.transpose(T, (0, 3, 4, 1, 2))
    return K, R, least

def least_d(m, U, pr, p):
    c, s = np.cos(m.thq)[:, :, None], np.sin(m.thq)[:, :, None]; b = np.inf
    for e, E in enumerate(m.ps):
        ta, p1, p2, r1, r2, q = m.fields(U, e); d = core(pr, p, (q, ta, p1, p2, r1, r2), E["psi"], c, s).min()
        if not d > 0: return -1.0
        b = min(b, d)
    return b
def newton(m, U, pr, p, tol=1e-10, maxit=14, verbose=False):
    size = np.inf
    for it in range(maxit):
        K, R, least = assemble(m, U, pr, p)
        if K is None: return U, False, least, size
        d = solve_step(m, K, R); size = abs(d).max(); lam = min(1.0, 1.0 / size)
        if verbose: print("    it %d step %.2e least D %.4f" % (it, size, least), flush=True)
        while True:
            V = U + lam * d; g = least_d(m, V, pr, p)
            if g > 0.1 * least: break
            lam /= 2
            if lam < 1e-3: return U, False, g, size
        U = V
        if size < tol: return U, True, g, size
    return U, size < 1e-7, g, size

class Profile:
    """T(x, 0) = value, T(x, 1) = (T', T'', T'''); the same for A.  None = zero"""
    def __init__(self, T=None, A=None): self.T, self.A = T, A
def line(c):
    """f = c (r - r0):  T = (1 - sqrt(1 - 4c^2 l(1-l)))/(2c)"""
    if c == 0: return None
    def T(l, d):
        q = 1 - 2 * l; w = np.sqrt(1 - c * c + c * c * q * q)
        return (1 - w) / (2 * c) if d == 0 else (c * q / w, -2 * c * (1 - c * c) / w ** 3, -12 * c ** 3 * (1 - c * c) * q / w ** 5)
    return T
def bends(v):
    """T' = tanh(w), w = v0 + sum v_j cos(j pi l), j = 1, 2, ...; v0 so that T(1) = 0"""
    v = np.asarray(v, float); j = np.arange(1, len(v) + 1) * np.pi
    if not abs(v).max() > 0: return None
    w = lambda l, d=0: sum(a * ((np.cos(b * l), -b * np.sin(b * l), -b * b * np.cos(b * l))[d]) for a, b in zip(v, j))
    gx, gw = np.polynomial.legendre.leggauss(200); gx, gw = (gx + 1) / 2, gw / 2; wx = w(gx)
    v0 = brentq(lambda s: gw @ np.tanh(wx + s), -abs(v).sum() - 1, abs(v).sum() + 1, xtol=1e-14)
    X = np.linspace(-0.5, 2.5, 6001); S = CubicSpline(X, np.tanh(w(X) + v0)).antiderivative(); S0 = S(0.0)
    def T(l, d):
        if d == 0: return S(l) - S0
        h = np.tanh(w(l) + v0); c = 1 - h * h; a, b = w(l, 1), w(l, 2); return h, c * a, c * (b - 2 * h * a * a)
    T.v0 = v0; T.wmax = abs(w(np.linspace(0, 1, 2001)) + v0).max(); return T
def twist(a):
    """A = (1-l)(a1 + a2 l + a3 l^2)"""
    P = np.polynomial.Polynomial([1, -1]) * np.polynomial.Polynomial(list(a)); d = [P.deriv(i) for i in (1, 2, 3)]
    return (lambda l, k: P(l) if k == 0 else tuple(q(l) for q in d)) if np.any(a) else None

def halfdisc(theta, d, L, k, q=0.4, n=2, bend=0, npsi=1):
    """mesh and boundary data of the straight sector 0 < azimuth < theta, pole at distance d on its axis.  bend = layers around l = 1/2 on the edges"""
    p = d * np.array([np.cos(theta / 2), np.sin(theta / 2)]); from solver_a import grade
    b = grade(L, q, (True, True), n)
    if bend:
        c = 0.25 * q ** np.arange(bend, -1, -1.0); b = np.unique(np.round(np.concatenate([b[(b < 0.24)], 0.5 - c, [0.5], 0.5 + c, b[b > 0.76]]), 14))
    e1 = np.array([np.cos(theta), np.sin(theta)]); an = lambda P: np.arctan2(P[1] - p[1], P[0] - p[0])
    pts = np.concatenate([np.stack([b, 0 * b]), np.stack([np.cos(theta * b), np.sin(theta * b)])[:, 1:], e1[:, None] * b[::-1][1:]], 1); a = np.unwrap(an(pts)); ne = len(b) - 1
    if not (np.diff(a) > 0).all() or abs(a[-1] - a[0] - 2 * np.pi) > 1e-9: raise ValueError("mesh")
    lo = 0.5 * q ** L; N = int(np.ceil(np.log(lo / (np.pi / 2)) / np.log(q))); psb = np.concatenate([[0], np.pi / 2 * (lo / (np.pi / 2)) ** (np.arange(N, -1, -1.0) / N)])
    if npsi > 1: hmax = np.pi / 2 / npsi / 1.5; psb = np.concatenate([np.linspace(x, y, int(np.ceil((y - x) / hmax - 1e-9)) + 1)[:-1] for x, y in zip(psb[:-1], psb[1:])] + [[np.pi / 2]])
    m = Mesh(a, psb, k); t = m.thn; e = np.stack([np.cos(t), np.sin(t)]); cr = lambda u, v: u[0] * v[1] - u[1] * v[0]; i = np.arange(m.nl) // k; s = np.zeros(m.nl)
    with np.errstate(all="ignore"):
        for sel, dd in ((i < ne, np.array([1.0, 0.0])), (i >= 2 * ne, e1)):
            l = cr(e, p) / cr(e, dd); s = np.where(sel, np.log(np.hypot(l * dd[0] - p[0], l * dd[1] - p[1])), s)
    pe = p[0] * e[0] + p[1] * e[1]; s = np.where((i >= ne) & (i < 2 * ne), np.log(-pe + np.sqrt(1 - d * d + pe ** 2)), s); m.ne3 = ne
    return m, s, p
def surface(theta, family, d=0.45, L=6, k=4, n=2, bend=0, npsi=1, step0=0.5, verbose=False, start=None):
    """family(x), 0 <= x <= 1, is a path of profiles from the static straight one"""
    m, s0, p = halfdisc(theta, d, L, k, n=n, bend=bend, npsi=npsi)
    if start is None:
        U = np.zeros((2, m.nl, m.M + 1)); U[0, :, 0] = s0; K, R, _ = assemble0(m, U, zero=True); U = U + solve_step(m, K, R)
        U, ok, g, r = newton(m, U, Profile(), p)
        if not ok: return None
    else: U = start
    x, h, old = 0.0, step0, None
    while x < 1:
        y = min(1.0, x + h); pr = family(y); V = U if old is None else U + (U - old[1]) * (y - x) / (x - old[0])
        with np.errstate(all="ignore"):
            W, ok, g, r = newton(m, V, pr, p)
            if not ok and old is not None: W, ok, g, r = newton(m, U, pr, p)
        if verbose: print("  path %.4f -> %.4f ok %s least D %.4f" % (x, y, ok, g), flush=True)
        if ok: old = (x, U); U, x = W, y; h *= 1.4
        else:
            h /= 2
            if h < 0.003: return None
    pr = family(1.0); return dict(m=m, U=U, p=p, pr=pr, least=least_d(m, U, pr, p), theta=theta, resid=r)
def flux(S, lines=None):
    """G'(theta): from the edge of O (several lines) through the pole to the common point.  Returns the mean over the middle lines of the arc and their spread"""
    m, U, p, pr = S["m"], S["U"], S["p"], S["pr"]; k, ne = m.k, m.ne3; g, w = np.polynomial.legendre.leggauss(16); g, w = (g + 1) / 2, w / 2
    from solver_a import gll
    _, dE = lag(m.nod, np.array([0.0, 1.0]), np.arange(k + 1.0)); out = []
    arc = np.arange(ne, 2 * ne + 1); mid = arc[len(arc) // 2]; lines = [mid + j for j in (-2, -1, 0, 1, 2)] if lines is None else lines
    def leg(e, counter):
        """line th = th_e (left end of element e)"""
        tot = 0.0; th = m.thb[e]; er, el = e % m.ne, (e - 1) % m.ne; fix = [0.0, 0.0]
        if counter:                              # exact slope of the arc data at the boundary; the error of the elements there dies out over one element
            pe, pn = p[0] * np.cos(th) + p[1] * np.sin(th), -p[0] * np.sin(th) + p[1] * np.cos(th); rh = np.exp(U[0, (er * k) % m.nl, 0]); ex = -pn * rh / (pe + rh) / rh
            fix = [ex - dE[z] @ U[0, m.line[c], 0] / m.J[c] for z, c in ((0, er), (1, el))]
        for j, E in enumerate(m.ps):
            a, b = m.psb[j], m.psb[j + 1]; nod = gll(k - 1) if j == 0 else m.nod; pw = np.concatenate([[0.0], np.arange(2.0, k + 1)]) if j == 0 else np.arange(k + 1.0)
            B, dB = lag(nod, g, pw); psi = a + (b - a) * g; u = U[:, :, E["dof"]]; f = u[:, (er * k) % m.nl] @ B.T; f1 = u[:, (er * k) % m.nl] @ dB.T / (b - a)
            f2 = [(np.einsum("i,fij->fj", dE[z], u[:, m.line[c]]) / m.J[c]) @ B.T / np.cos(psi) for z, c in ((0, er), (1, el))]; r = 0
            for q, x, c in zip(f2, fix, (er, el)):
                q = np.stack([q[0] + x * np.exp(-(2 * psi / m.J[c]) ** 2), q[1]])
                D, F, X = core(pr, p, (f[0], f[1], f1[0], q[0], f1[1], q[1]), psi, np.cos(th), np.sin(th), True); r = r + 0.5 * F / np.sin(psi) ** 2
            if not counter and j < 3:            # the innermost cells at the common point are not resolved; the density is constant there up to O(psi)
                if j == 2: r0 = r[0]; tot += a * r0
                else: continue
            if counter: r = r - (f1[0] * np.sin(psi) + np.cos(psi)) / (np.exp(f[0]) * np.sin(psi) ** 2)
            tot += (b - a) * (w @ r)
        return tot
    c = -leg(0, False) - np.exp(-U[0, 0, -1])
    v = np.array([leg(e, True) for e in lines]) + c; return v[len(v) // 2], v.max() - v.min()
def area(S, deltas, ratio=6.0, nq=12):
    """weighted renormalised area F_W (corner weights in physical coordinates), as in solver A"""
    m0, U, p, pr = S["m"], S["U"], S["p"], S["pr"]; m = Mesh(m0.thb, m0.psb, m0.k, nq); th = S["theta"]; cs = [(0, 0), (1.0, 0), (np.cos(th), np.sin(th))]
    u0 = U[:, m.line][..., 0]; s0 = np.einsum("qi,ei->eq", m.Bt, u0[0]); q2 = np.einsum("qi,ei->eq", m.dBt, u0[0]) / m.J[:, None]; ct, st = np.cos(m.thq), np.sin(m.thq); z0 = 0 * s0
    def W(X, de):
        a = pr.A(X["l"], 0) if pr.A else 0.0; x, y = np.cos(a) * X["x"] - np.sin(a) * X["y"], np.sin(a) * X["x"] + np.cos(a) * X["y"]; r = 1.0
        for c in cs: r = r * step(np.log(np.maximum((x - c[0]) ** 2 + (y - c[1]) ** 2 + X["z"] ** 2 - X["t"] ** 2, 1e-300) / de ** 2) / (2 * np.log(ratio)))
        return r
    D0, _, X0 = core(pr, p, (s0, z0, z0, q2, z0, z0), z0, ct, st, True); f0 = np.sqrt(D0); W0 = [W(X0, de) for de in deltas]; out = np.array([-(m.wt * w * f0).sum() for w in W0])
    for e, E in enumerate(m.ps):
        ta, p1, p2, r1, r2, s = m.fields(U, e); D, _, X = core(pr, p, (s, ta, p1, p2, r1, r2), E["psi"], ct[:, :, None], st[:, :, None], True); f = np.sqrt(D)
        out += [(m.wt[:, :, None] * E["w"] * E["c"] / E["s"] ** 2 * (W(X, de) * f - (w * f0)[:, :, None])).sum() for de, w in zip(deltas, W0)]
    return out
