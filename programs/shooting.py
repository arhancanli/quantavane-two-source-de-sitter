# Floating point check of Theorem 2: numerical solutions from the horizon outwards. Not used in the proofs. Units m = 1.
# Taylor method for equations (2), (3): Taylor coefficients of r(z) and H(z) by recursion, order 20, variable step.
# d = r_h f'(r_h) - 1 is the free parameter at the horizon, d = 0 is Schwarzschild.
#   d > 0: the solution is followed while B < 0 < Q;  exit "B" (B = 0) or "Q" (Q = 0).
#   d < 0: the solution is followed while Q < 0 < B, s > 0;  exit "Q" (Q = 0) or "E" (the set H' < 0, q < 0, p < 0, or B < 0, or s = 0).
import sys
from math import log, exp
N = 20
SIXTH = 1 / 6
def horizon_series(rh, d):
    q = 6 * (1 + d); p = -(6 * rh * rh * (1 - q / 6) + q * q / 2 - 2 * q); r = [rh]; H = [0.0, -1.0, (q - 2) / 2, p / 6]
    for k in range(N - 2):
        t = (k + 1) * sum(H[i] * (k + 2 - i) * r[k + 2 - i] for i in range(2, k + 2)) + SIXTH * sum((i + 2) * (i + 1) * H[i + 2] * r[k - i] for i in range(k + 1)) + 2 * SIXTH * r[k]
        r.append(t / (k + 1) ** 2)
        if k >= 1: next_H(r, H)
    return r, H
def next_H(r, H):
    j = len(H) - 4; H.append(6 * sum(r[i] * r[j + 2 - i] * (j + 2 - i) * (j + 1 - 3 * i) for i in range(j + 3)) / ((j + 4) * (j + 3) * (j + 2) * (j + 1)))
def series(Y):
    r = [Y[0], Y[1]]; H = [Y[2], Y[3], Y[4] / 2, Y[5] / 6]
    for k in range(N - 2):
        t = (k + 1) * sum(H[i] * (k + 2 - i) * r[k + 2 - i] for i in range(1, k + 2)) + SIXTH * sum((i + 2) * (i + 1) * H[i + 2] * r[k - i] for i in range(k + 1)) + 2 * SIXTH * r[k]
        r.append(-t / (H[0] * (k + 1) * (k + 2))); next_H(r, H)
    return r, H
def radius(c):
    s = max(abs(c[0]), abs(c[1]), 1e-3); m = max((abs(c[j]) / s) ** (1 / j) for j in range(len(c) - 4, len(c))); return 1 / max(m, 1e-9)
def at(r, H, z):
    o = [0.0] * 6
    for j in range(len(r) - 1, -1, -1): o[1] = o[1] * z + o[0]; o[0] = o[0] * z + r[j]
    for j in range(len(H) - 1, -1, -1): o[5] = o[5] * z + o[4]; o[4] = o[4] * z + o[3]; o[3] = o[3] * z + o[2]; o[2] = o[2] * z + H[j]
    o[4] *= 2; o[5] *= 6; return o
def values(Y):
    r, r1, H, H1, H2, p = Y; q = H2 + 2; f = -H * r1 * r1 / (r * r); xi = -(2 * H * r1 / r + H1) * r1 / r
    return r, r1, f, q, p, q - 6 * xi, 1 - f - xi, H1, 6 * (H1 * r * r1 + 3 * H * r1 * r1 + r * r) - H1 * p + q * q / 2 - 2 * q
def run(rh, d, rmax=60.0):
    "exit, H' there, radius of the light ring, (|Q|, r(1-f)) where |Q| is smallest outside the light ring, largest violation of the constraint"
    r, H = horizon_series(rh, d); z = 0.12 * min(radius(r), radius(H[1:])); ring = None; best = (9e9, 0); err = 0.0; old = None
    for _ in range(4000):
        for part in (0.25, 0.5, 0.75, 1.0):
            Y = at(r, H, part * z); R, r1, f, q, p, Q, B, H1, c = values(Y); err = max(err, abs(c) / (1 + 6 * R * R + q * q + abs(H1 * p)))
            if old and old[1] <= 0 < H1 and ring is None: ring = old[0] + (R - old[0]) * old[1] / (old[1] - H1)
            old = (R, H1)
            if ring: best = min(best, (abs(Q), R * (1 - f)))
            if d > 0:
                if Q <= 0: return 'Q', H1, ring, best, err
                if B >= 0: return 'B', H1, ring, best, err
            else:
                if r1 <= 0 or B < 0 or (H1 < 0 and q < 0 and p < 0): return 'E', H1, ring, best, err
                if Q >= 0: return 'Q', H1, ring, best, err
            if R > rmax: return '-', H1, ring, best, err
        r, H = series(Y); z = 0.12 * min(radius(r), radius(H))
    return '?', H1, ring, best, err
def dstar(rh, n):
    lo, hi = (1e-6, 60 * rh * rh + 20) if rh > 0.876164 else (-1 + 1e-6, -1e-6); low = 'B' if rh > 0.876164 else 'E'
    for _ in range(n):
        m = (lo + hi) / 2; e = run(rh, m)[0]
        if e == low: lo = m
        else: hi = m
    a, b = run(rh, lo), run(rh, hi); return (lo + hi) / 2, min(a, b, key=lambda x: x[3])
def growth(mu, tmax=60.0):
    "sign of the growing part of the regular solution of the linear system (15) for (b, psi) on Schwarzschild, b(1) = 1"
    k0 = (mu - 2) / 3
    def rhs(L, b, p):
        x = exp(L); t = 1 + x; f = x / t; n = 2 - 3 / t; k = (mu * t ** 3 - 2) / 3
        return (-(f + k * n) * b + n * n * p), ((4 * f - 1 / t + k * n) * p - k * (1 + k) * b)
    L, b, p, hh = log(1e-5), 1.0, -k0, 0.03
    while True:
        k1 = rhs(L, b, p); k2 = rhs(L + hh / 2, b + hh / 2 * k1[0], p + hh / 2 * k1[1]); k3 = rhs(L + hh / 2, b + hh / 2 * k2[0], p + hh / 2 * k2[1]); k4 = rhs(L + hh, b + hh * k3[0], p + hh * k3[1])
        b += hh / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]); p += hh / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]); L += hh; t = 1 + exp(L)
        if t > 1.55:
            f = 1 - 1 / t; n = 2 - 3 / t; k = (mu * t ** 3 - 2) / 3; S = n * p - k * b                       # S = sigma
            if b * S > 0 and mu * t * t > 4 * f and 3 * mu * t * t > 4: return (1 if b > 0 else -1), t       # b and sigma keep the same sign from here on: growing
        if t > tmax or abs(b) + abs(p) > 1e200: return 0, t
if __name__ == '__main__':
    bad = 0
    def check(ok, text):
        global bad
        bad += not ok; print(text, '' if ok else ' FAILED')
    grid = [0.02 * j for j in range(1, 31)] + [0.7, 0.75, 0.76, 0.775, 0.78, 0.8, 0.9, 1, 1.2, 1.5, 2, 2.5, 3, 4]; s = [growth(m)[0] for m in grid]
    check(0 not in s and all(a >= b for a, b in zip(s, s[1:])) and s[0] == 1 and s[-1] == -1, 'linear problem: the growing part changes its sign once on %d values of mu = (m r_h)^2 between %.2f and %g' % (len(grid), grid[0], grid[-1]))
    lo, hi = 0.76, 0.775
    for _ in range(26): m = (lo + hi) / 2; lo, hi = (m, hi) if growth(m)[0] > 0 else (lo, m)
    pst = lo ** 0.5; check(0.876154 < pst < 0.876163, 'threshold: mu* = %.6f, p* = %.6f, inside the proved bounds 0.876154 < p* < 0.876163' % (lo, pst))
    err = 0.0
    for rh, dv in ((0.4, (-.97, -.9, -.8, -.5, -.1)), (0.8, (-.9, -.3, -.12, -.05)), (0.95, (.05, .15, .5, 3)), (2.0, (.1, 1, 4, 7, 40))):
        e = [run(rh, d) for d in dv]; w = ''.join(x[0] for x in e); err = max([err] + [x[4] for x in e]); ok = w.strip('B' if rh > pst else 'E').strip('Q') == '' and w[0] + w[-1] == ('BQ' if rh > pst else 'EQ') and all(x[1] > 0 for x in e if x[0] == 'B')
        check(ok, 'm r_h = %.2f: exits for d = %s: %s' % (rh, ', '.join('%g' % d for d in dv), w))
    print('  m r_h      d*           2M/r_h    light ring/r_h')
    for rh, n in ((0.5, 44), (0.87, 44), (0.88, 44), (1.0, 44), (1.5, 44)):
        d, x = dstar(rh, n); m = x[3][1] / rh; ring = x[2] / rh; err = max(err, x[4])
        ok = (d > 0) == (rh > pst) and (m < 1) == (rh > pst) and (ring < 1.5) == (rh > pst); check(ok, '  %.2f  %14.10f  %8.4f  %8.4f' % (rh, d, m, ring))
        if rh == 1.0: check(abs(d - 0.36330187862793) < 1e-9, '  difference to the certified value of Goldstein and Jejjala at m r_h = 1: %.1e' % (d - 0.36330187862793))
    check(err < 1e-7, 'largest relative violation of the constraint (4): %.1e' % err)
    SIXTH = 1.01 / 6; e = run(1.0, 0.3)[4]; SIXTH = 1 / 6; check(e > 1e-4, 'control, equation (3) with a wrong factor: the constraint is violated by %.1e, as it must be' % e)
    print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS DID NOT PASS' % bad); sys.exit(bad != 0)
