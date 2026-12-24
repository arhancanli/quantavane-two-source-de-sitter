#!/usr/bin/env python3
"""Extremal charged Gauss-Bonnet holes, K = 1, r_h = 1, W = psi + a psi^2 - lam (Takahashi 1209.2867, (72), leading order in f at a double zero).
U_h = matrix of V/f at the horizon, k = f''/2.  A growing mode exists if the smallest eigenvalue of U_h is below -k/4 (Breitenlohner-Freedman).
Control: a = 0 must give the Kodama-Ishibashi values, U_-+ from hep-th/0308128 as used in our paper on charged holes. """
import math
def horizon(n, a, lam):
    Q2 = ((n - 1) + (n - 3) * a - (n + 1) * lam) / (n - 1); T = 1 + 2 * a; T1 = (n - 1) + 2 * (n - 3) * a
    k = n * (n - 1) * Q2 / T - T1 / T; T2 = (n - 1) * (n - 2) * T - 8 * a * (n - 1) + 2 * a * (6 - 2 * k)
    return Q2, T, T1, T2, k
def eig(n, a, lam, l):
    Q2, T, T1, T2, k = horizon(n, a, lam); g = l * (l + n - 1); m = g - n; A = 2 * g; eps2 = n * (n - 1) * Q2
    ug = g / n * (4 * m * T1 / (A * T) - T2 / T1); ue = g * (1 + 4 * eps2 / (A * T)); uc = -math.sqrt(m / n) * math.sqrt(T1) / A * g * 4 * math.sqrt(eps2) / T * SC
    d = math.hypot((ug - ue) / 2, uc); return (ug + ue) / 2 - d, (ug + ue) / 2 + d, k
SC = 1.0
def ki(n, lam, l):          # Einstein-Maxwell: U_- = g(2m-(n-2)A)/(2H_-), U_+ = g(1+(2/n) rH_+'/H_+), s = 1 at the horizon
    q = ((n - 1) - (n + 1) * lam) / (n - 1); x = 1 - lam + q; g = l * (l + n - 1); m = g - n
    A = ((n + 1) * x + math.sqrt((n + 1) ** 2 * x * x + 16 * m * q)) / 2; Hm = m + n * A / 2; Hp = 1 - 2 * n * q / A
    return g * (2 * m - (n - 2) * A) / (2 * Hm), g * (1 + 2 / n * (n - 1) * 2 * n * q / A / Hp)
if __name__ == '__main__':
    worst = {}
    for SC in (1.0, 1.02):
        w = 0
        for n in (3, 4, 5, 6, 9):
            for lam in (-1.0, 0.0, 0.2):
                for l in (2, 3, 7):
                    e = eig(n, 0.0, lam, l); r = ki(n, lam, l); w = max(w, abs(e[0] - r[0]) / abs(r[1]), abs(e[1] / r[1] - 1))
        worst[SC] = w
    print('Einstein limit, largest relative error, off-diagonal term as printed, and (control) times 1.02:', ['%.2e' % v for v in worst.values()])
    SC = 1.0
    assert worst[1.0] < 1e-12 and worst[1.02] > 1e-4
    for lab, lam in (('flat', 0.0), ('AdS lam=-1', -1.0), ('AdS lam=-10', -10.0), ('dS lam=0.1', 0.1), ('dS lam=0.3', 0.3)):
        for n in range(3, 10):
            out = []; prev = None
            for i in range(-400, 401):
                a = 10 ** (i / 100); Q2, T, T1, T2, k = horizon(n, a, lam); conv = T2 >= 0 and 2 * T1 ** 2 - T * T2 >= 0
                bad = [l for l in range(2, 40) if eig(n, a, lam, l)[0] / k < -0.25] if k > 0 else 'k<=0'
                key = (conv, tuple(bad[:3]) if bad != 'k<=0' else bad)
                if key != prev: out.append('a=%.4g: convex=%s unstable l=%s' % (a, conv, key[1])); prev = key
            print('D=%d %s | ' % (n + 2, lab) + ' | '.join(out[:7]))
