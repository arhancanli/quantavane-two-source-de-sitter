#!/usr/bin/env python3
"""Finds the certificates (floating point, numpy). They are proved by check_certificates.py, which does not use this file."""
import json, math, numpy as np
def fields(n, a, R, r, l=2):
    lam = (R ** (n - 1) + a * R ** (n - 3) - 1 - a) / (R ** (n + 1) - 1); mu = 1 + a - lam; g = l * (l + n - 1); m = g - n
    z = 4 * a * mu / r ** (n + 1); Y = 1 + 4 * a * lam + z; S = np.sqrt(Y); t = (n + 1) / 2 * z / Y; tau = n - 1 - t; rho = (n * (n - 1) - 3 * n * t + 3 * t * t) / tau
    X = n * (n + 1) / 2 * mu / (r ** (n - 1) * S); H = m + X; f = 1 - 2 * r * r * (lam + mu / r ** (n + 1)) / (1 + S); return g, tau, rho, X, H, f, tau / (r ** n * S) / H ** 2
def ground(n, a, R, deg=12):
    x, w = np.polynomial.legendre.leggauss(80); r = 1 + (R - 1) * (x + 1) / 2; g, tau, rho, X, H, f, om = fields(n, a, R, r); V = np.polynomial.chebyshev.chebvander(x, deg)
    D = np.stack([np.polynomial.chebyshev.chebval(x, np.polynomial.chebyshev.chebder(np.eye(deg + 1)[j])) if j else 0 * x for j in range(deg + 1)], 1) * 2 / (R - 1)
    K = (D * (w * om * f * r * r)[:, None]).T @ D + (V * (w * om * g / n * (rho - 2 * tau * X / H))[:, None]).T @ V; M = (V * (w * om)[:, None]).T @ V
    L = np.linalg.inv(np.linalg.cholesky(M)); e, U = np.linalg.eigh(L @ K @ L.T); c = L.T @ U[:, 0]; c /= np.polynomial.chebyshev.chebval(-1, c); return e[0], c
if __name__ == '__main__':
    rows = [(3, .95), (3, .9), (3, .8), (3, .7), (4, .935), (4, .884), (4, .768), (4, .662), (5, .98), (5, .912), (5, .792), (5, .737), (6, .999), (6, .957), (6, .881), (6, .845), (7, .9), (8, .9), (9, .9)]; out = []
    for n, q in rows:
        R = 1 / q; lo, hi = .05, 6.
        for _ in range(50):
            mid = (lo + hi) / 2; lo, hi = (mid, hi) if ground(n, mid, R)[0] > 0 else (lo, mid)
        am, ap = float('%.5g' % (lo * .998)), float('%.5g' % (lo * 1.002)); row = dict(n=n, q=str(q), am=repr(am), ap=repr(ap))
        for k, aa in (('stable', am), ('unstable', ap)): e, c = ground(n, aa, R); row[k] = [repr(float('%.12g' % v)) for v in np.polynomial.chebyshev.cheb2poly(c)]; row['e_' + k] = e
        out.append(row); print('D=%d rh/rc=%s a_crit~%.5f  mu0 %.2e %.2e' % (n + 2, q, lo, row['e_stable'], row['e_unstable']))
    json.dump(out, open('certificates.json', 'w'), indent=0)
