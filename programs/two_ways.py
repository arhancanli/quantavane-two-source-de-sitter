"""E(s) = G(pi+s) - G(pi-s) + 2s in two ways.  C_m for m equal wedges is E(pi/m) >= 0.
way 1: difference of renormalised areas (corner weights in physical coordinates);
way 2: integral over s of E'(s) = 2 + G'(pi+s) + G'(pi-s), each G' the flux of the rotation field through one curve of one surface, cut at the common height z0 at the centre (the logarithms cancel)."""
from solver_c import *
from solver_a import gll, Mesh, step
def family(b, t):
    b, t = np.array(b, float), np.array(t, float); return lambda x: Profile(bends(b * x) if len(b) and abs(b).max() > 0 else None, twist(t * x) if len(t) and abs(t).max() > 0 else None)
def tip_leg(S, z0):
    """flux through the chart line from height z0 near the centre to the pole"""
    m, U, p, pr = S["m"], S["U"], S["p"], S["pr"]; k = m.k; g, w = np.polynomial.legendre.leggauss(16); g, w = (g + 1) / 2, w / 2; _, dE = lag(m.nod, np.array([0.0, 1.0]), np.arange(k + 1.0)); th = m.thb[0]; er, el = 0, m.ne - 1
    def dens(j, psi):
        a, b = m.psb[j], m.psb[j + 1]; E = m.ps[j]; nod = gll(k - 1) if j == 0 else m.nod; pw = np.concatenate([[0.0], np.arange(2.0, k + 1)]) if j == 0 else np.arange(k + 1.0)
        B, dB = lag(nod, (psi - a) / (b - a), pw); u = U[:, :, E["dof"]]; f = u[:, 0] @ B.T; f1 = u[:, 0] @ dB.T / (b - a); f2 = [(np.einsum("i,fij->fj", dE[z], u[:, m.line[c]]) / m.J[c]) @ B.T / np.cos(psi) for z, c in ((0, er), (1, el))]
        r = sum(0.5 * core(pr, p, (f[0], f[1], f1[0], q[0], f1[1], q[1]), psi, np.cos(th), np.sin(th), True)[1] / np.sin(psi) ** 2 for q in f2); return r, np.exp(f[0]) * np.sin(psi)
    tot = 0.0
    for j in range(len(m.ps) - 1, -1, -1):
        a, b = m.psb[j], m.psb[j + 1]; r, z = dens(j, a + (b - a) * g)
        lo = max(a, brentq(lambda q: dens(j, np.array([q]))[1][0] - z0, a, b)) if dens(j, np.array([a]))[1][0] < z0 else a
        r, _ = dens(j, lo + (b - lo) * g); tot += (b - lo) * (w @ r)
        if lo > a: break
    return tot
def slope(S, z0):
    m, k = S["m"], S["m"].k; full = flux(S); g, w = np.polynomial.legendre.leggauss(16)
    # flux(S) = rim leg - leg(centre); replace its centre leg by the one cut at z0
    return full[0] + centre_leg(S) - tip_leg(S, z0), full[1]
def centre_leg(S):
    """the centre leg as computed inside flux()"""
    m, U, p, pr = S["m"], S["U"], S["p"], S["pr"]; j2 = 2; a = m.psb[j2]; tot = 0.0; import types
    k = m.k; g, w = np.polynomial.legendre.leggauss(16); g, w = (g + 1) / 2, w / 2; _, dE = lag(m.nod, np.array([0.0, 1.0]), np.arange(k + 1.0)); th = m.thb[0]; er, el = 0, m.ne - 1
    for j, E in enumerate(m.ps):
        if j < 2: continue
        a, b = m.psb[j], m.psb[j + 1]; B, dB = lag(m.nod, g, np.arange(k + 1.0)); psi = a + (b - a) * g; u = U[:, :, E["dof"]]; f = u[:, 0] @ B.T; f1 = u[:, 0] @ dB.T / (b - a); f2 = [(np.einsum("i,fij->fj", dE[z], u[:, m.line[c]]) / m.J[c]) @ B.T / np.cos(psi) for z, c in ((0, er), (1, el))]
        r = sum(0.5 * core(pr, p, (f[0], f[1], f1[0], q[0], f1[1], q[1]), psi, np.cos(th), np.sin(th), True)[1] / np.sin(psi) ** 2 for q in f2)
        if j == 2: tot += a * r[0]
        tot += (b - a) * (w @ r)
    return tot
def area_e(S, deltas, ratio=6.0, nq=12):
    """weighted renormalised area as solver_c.area, but the corner weights depend on the coordinate distance, not on the invariant one.  Allowed for the difference of the angles pi+s and pi-s: at the centre the two surfaces have the same tangent cone (complements), at the rim the corners are turned copies.  Too small deltas need a finer mesh (steep profile, L5: 0.1 and 0.05 agree with the fluxes to 5e-3, 0.025 is off by 0.06)."""
    m0, U, p, pr = S["m"], S["U"], S["p"], S["pr"]; m = Mesh(m0.thb, m0.psb, m0.k, nq); th = S["theta"]; cs = [(0, 0), (1.0, 0), (np.cos(th), np.sin(th))]
    u0 = U[:, m.line][..., 0]; s0 = np.einsum("qi,ei->eq", m.Bt, u0[0]); q2 = np.einsum("qi,ei->eq", m.dBt, u0[0]) / m.J[:, None]; ct, st = np.cos(m.thq), np.sin(m.thq); z0 = 0 * s0
    def W(X, de):
        a = pr.A(X["l"], 0) if pr.A else 0.0; x, y = np.cos(a) * X["x"] - np.sin(a) * X["y"], np.sin(a) * X["x"] + np.cos(a) * X["y"]; r = 1.0
        for c in cs: r = r * step(np.log(np.maximum((x - c[0]) ** 2 + (y - c[1]) ** 2 + X["z"] ** 2, 1e-300) / de ** 2) / (2 * np.log(ratio)))
        return r
    D0, _, X0 = core(pr, p, (s0, z0, z0, q2, z0, z0), z0, ct, st, True); f0 = np.sqrt(D0); W0 = [W(X0, de) for de in deltas]; out = np.array([-(m.wt * w * f0).sum() for w in W0])
    for e, E in enumerate(m.ps):
        ta, p1, p2, r1, r2, s = m.fields(U, e); D, _, X = core(pr, p, (s, ta, p1, p2, r1, r2), E["psi"], ct[:, :, None], st[:, :, None], True); f = np.sqrt(D)
        out += [(m.wt[:, :, None] * E["w"] * E["c"] / E["s"] ** 2 * (W(X, de) * f - (w * f0)[:, :, None])).sum() for de, w in zip(deltas, W0)]
    return out
def way1(s, fam, L, k, n, npsi, deltas=(0.1, 0.05), step0=0.5):
    S3, S2 = (surface(np.pi + q * s, fam, L=L, k=k, n=n, npsi=npsi, step0=step0) for q in (1, -1))
    if S3 is None or S2 is None: return np.nan, np.nan, S3, S2
    d = area_e(S3, deltas) - area_e(S2, deltas) + 2 * s; return d[-1], abs(d[-1] - d[0]), S3, S2
def way2(s, fam, L, k, n, npsi, z0=(0.01, 0.005), ng=3, step0=0.5):
    g, w = np.polynomial.legendre.leggauss(ng); g, w = (g + 1) / 2 * s, w / 2 * s; tot = np.zeros(len(z0)); sp = 0.0
    for x, c in zip(g, w):
        for q in (1, -1):
            S = surface(np.pi + q * x, fam, L=L, k=k, n=n, npsi=npsi, step0=step0)
            if S is None: return np.nan, np.nan
            v = [slope(S, z) for z in z0]; tot += c * (1 + np.array([a[0] for a in v])); sp = max(sp, v[0][1])
    return tot[-1], max(abs(tot[-1] - tot[0]), 2 * s * sp)
