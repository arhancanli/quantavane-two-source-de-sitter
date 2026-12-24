"""mirror65.py M CASE ...   untwisted edges, s = pi/M: E(s) from the fluxes through the mirror curves, and 2s(1+l), l = finite part of (area of the surface of revolution of the outer mirror curve of the angle pi+s)/(2 pi).
One RESULT line per profile; exit code 1 if a value is missing or E(s) is not above 2s(1+l).
E'(s) = 2 + G'(pi+s) + G'(pi-s), cut at the same height z0 at the common point (the logarithms cancel)."""
from solver_c import *
from solver_a import gll
from scipy.interpolate import LinearNDInterpolator
def curve(S, e, n=500):
    """points (y along the bisector, x across, z, t) and psi on the chart line th = left end of element e"""
    m, U, p, pr = S["m"], S["U"], S["p"], S["pr"]; k = m.k; th = m.thb[e]; er = e % m.ne; out = []
    g = (1 - np.cos(np.linspace(0, np.pi, n))) / 2
    for j, E in enumerate(m.ps):
        a, b = m.psb[j], m.psb[j + 1]; nod = gll(k - 1) if j == 0 else m.nod; pw = np.concatenate([[0.0], np.arange(2.0, k + 1)]) if j == 0 else np.arange(k + 1.0)
        B, _ = lag(nod, g, pw); psi = a + (b - a) * g; f = U[:, (er * k) % m.nl][:, E["dof"]] @ B.T
        out.append(place(S, f[0], f[1], psi, th))
    return np.concatenate(out, 1)
def place(S, s, ta, psi, th):
    p, pr = S["p"], S["pr"]; h = S["theta"] / 2; x, y, z = p[0] + np.exp(s) * np.cos(psi) * np.cos(th), p[1] + np.exp(s) * np.cos(psi) * np.sin(th), np.exp(s) * np.sin(psi); l = np.sqrt(x * x + y * y + z * z)
    t = (sum(w * pr.T(l + KAP * c * z, 0) for w, c in zip(KW, KS)) if pr.T else 0) + np.exp(s) * ta
    return np.stack([x * np.cos(h) + y * np.sin(h), x * np.sin(h) - y * np.cos(h), z, t])
def weights(c, z0, rim):
    """integral of y/z^2 |dl| over z > z0 (rim: minus dz/z^2 along the first climb); parts y > 0 and y < 0"""
    y, _, z, t = c; dl = np.sqrt(np.maximum(np.diff(y) ** 2 + np.diff(z) ** 2 - np.diff(t) ** 2, 0)); f = 0.5 * (y[1:] / z[1:] ** 2 + y[:-1] / np.maximum(z[:-1], 1e-300) ** 2)
    ok = z[:-1] >= z0; v = f * dl; pos = (y[1:] + y[:-1]) > 0; return (v * (ok & pos)).sum(), (v * (ok & ~pos)).sum()
def flux2(S, z0t, z0r):
    m = S["m"]; ne = m.ne3; arc = np.arange(ne, 2 * ne + 1); mid = arc[len(arc) // 2]; A, B = curve(S, mid), curve(S, 0)
    h = S["theta"] / 2; assert abs(abs(m.thb[mid] - h) % (2 * np.pi)) < 1e-9, (m.thb[mid], h)
    # rim: cut at z0r, remove 1/z0r (the surface is O(z^3) from the hemisphere there); refine by exact end point through interpolation
    def cut(c, z0):
        i = np.where(c[2] >= z0)[0][0]; w = (z0 - c[2, i - 1]) / (c[2, i] - c[2, i - 1]); q = (1 - w) * c[:, i - 1] + w * c[:, i]; return np.concatenate([q[:, None], c[:, i:]], 1)
    a, b = weights(cut(A, z0r), 0, True), weights(cut(B, z0t), 0, False)
    plus, minus = a[0] + b[0] - 1 / z0r, a[1] + b[1]; return plus + minus, plus, (A, B)
def cloud(S):
    m, U = S["m"], S["U"]; P = []
    for e, E in enumerate(m.ps):
        ta, p1, p2, r1, r2, s = m.fields(U, e); P.append(place(S, s, ta, E["psi"] + 0 * s, m.thq[:, :, None] + 0 * s).reshape(4, -1))
    y, x, z, t = np.concatenate(P, 1); keep = x > 1e-9; return np.hypot(x, y)[keep], z[keep], np.arctan2(x, y)[keep], t[keep]
B = lambda *v: (lambda x: Profile(bends([x * q for q in v])))
cases = dict(static=lambda x: Profile(), line6=lambda x: Profile(line(0.6 * x)), line9=lambda x: Profile(line(0.9 * x)), b1=B(1.5), b2=B(0, 1.5), b3=B(0, 0, 1.5), b12=B(1.0, 1.0), b13=B(2.0, 0, 1.0), b3s=B(0, 0, 2.5), line97=lambda x: Profile(line(0.97 * x)))
def run(name, s, L=5, k=4, npsi=2, z0t=0.004, z0r=0.03, ng=3):
    t0 = time.time(); fam = cases[name]; g, w = np.polynomial.legendre.leggauss(ng); g, w = (g + 1) / 2 * s, w / 2 * s; Ep = []
    for x in g:
        v = [flux2(surface(np.pi + q * x, fam, d=0.45, L=L, k=k, npsi=npsi), z0t, z0r)[0] for q in (1, -1)]; Ep.append(2 + sum(v))
    E = float(w @ Ep); S3, S2 = (surface(np.pi + q * s, fam, d=0.45, L=L, k=k, npsi=npsi) for q in (1, -1)); f3, plus, _ = flux2(S3, z0t, z0r); f2 = flux2(S2, z0t, z0r)[0]
    r3, z3, p3, t3 = cloud(S3); r2, z2, p2, t2 = cloud(S2); I3 = LinearNDInterpolator(np.stack([r3, z3], 1), p3); q3 = I3(np.stack([r2, z2], 1)); ok = np.isfinite(q3) & (z2 > 0.03) & (np.hypot(r2, z2) < 0.97); mar = np.minimum(q3 - s, np.pi - q3)[ok] - p2[ok]; o = np.argsort(mar)[:4]; print("   worst (r, z, phi2, margin)", np.round(np.stack([r2[ok][o], z2[ok][o], p2[ok][o], mar[o]], 1), 3).tolist(), " share below -0.002: %.4f, with hypot in (0.1, 0.95) and z>0.05: %.4f" % ((mar < -0.002).mean(), (mar[(np.hypot(r2, z2)[ok] > 0.1) & (np.hypot(r2, z2)[ok] < 0.95) & (z2[ok] > 0.05)]).min()))
    print("RESULT %s s=%.4f E'(nodes) %s E'(s) %.4f E(s) %.5f bound 2s(1+l) %.5f  l_plus %.5f  Q_m=%.4f at m=pi/s  graph margin min %.4f of %d points  L%d k%d z0 %g %g  %.0f s" % (
        name, s, np.round(Ep, 4).tolist(), 2 + f3 + f2, E, 2 * s * (1 + plus), plus, np.pi / s * E, mar.min(), ok.sum(), L, k, z0t, z0r, time.time() - t0), flush=True); return bool(np.isfinite(E) and np.isfinite(plus) and plus > -1 and E > 2 * s * (1 + plus))
if __name__ == "__main__": sys.exit(0 if all([run(q, np.pi / float(sys.argv[1]), L=6, k=4) for q in sys.argv[2:]]) else 1)
