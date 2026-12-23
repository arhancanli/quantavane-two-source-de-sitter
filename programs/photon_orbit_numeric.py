# Numerical test of Theorems 1 and 5 that does not use the formulas of the proofs. Needs mpmath. 50 digits.
# A black hole is given by the ratios of its horizon radii. From the metric components on the equator (or along the fibre) the program computes
#   the angular velocity of circular null orbits and its stationary points in r_+ < r < r_c (the circular photon orbits),
#   the growth rate lambda from the second derivative of (dr/dt)^2 at fixed impact parameter,
#   the surface gravities from the norm of the Killing field d_t + Omega_i d_phi close to the horizon.
# Tests: Kerr-de Sitter  lambda < kappa_+ (1 - (r_s-r_+)^2/(3 r_+^2)),  kappa_+ < (r_-/r_+) kappa_-;
#        Myers-Perry-de Sitter with equal spins  lambda < kappa_-  and  lambda < kappa_+ (for D >= 7 the last one is not proved);  D = 5: kappa_+ < (r_-/r_+)^2 kappa_-;
#        the one-variable inequality (38), which would give lambda < kappa_+ for D >= 7, on a grid in ordinary floating point numbers.
# Control: the counter-rotating orbit violates lambda < kappa_- for some of the same black holes.
import math, random
import mpmath as mp
mp.mp.dps = 50
bad = 0
def check(ok, text):
    global bad
    bad += not ok; print(("ok      " if ok else "FAILED  ") + text)

def kds(x, z):
    """Kerr-de Sitter with r_-/r_+ = x, r_c/r_+ = z and L = 1"""
    R = [mp.mpf(x), mp.mpf(1), mp.mpf(z)]; t = sum(R); pairs = R[0] * R[1] + R[0] * R[2] + R[1] * R[2]
    e4 = R[0] * R[1] * R[2] * t; e2 = t * t - pairs; S = 2 / (e2 + mp.sqrt(e2**2 + 4 * e4)); s = mp.sqrt(S)
    a = mp.sqrt(e4) * S; M = S * s * (t * pairs - R[0] * R[1] * R[2]) / 2; X = 1 + a * a
    def metric(r):
        D = (r * r + a * a) * (1 - r * r) - 2 * M * r; n = X * X * r * r
        return (a * a - D) / n, a * (D - r * r - a * a) / n, ((r * r + a * a)**2 - a * a * D) / n, D / (r * r)
    return [s * v for v in R], [a / (s * s * v * v + a * a) for v in R], metric

def mpds(n, x, y):
    """Myers-Perry-de Sitter, D = 2n+3, equal spins, with r_-^2/r_+^2 = x and r_+^2 = y, or None"""
    zp = mp.mpf(y); zm = x * zp; hm = -(1 - zm) * zm**(n + 1); hp = -(1 - zp) * zp**(n + 1)
    p = (hm - hp) / (zp - zm); q = hm + p * zm                # f = 1 - z - p z^-n + q z^-(n+1), p = mu(1+a^2), q = mu a^2
    f = lambda z: 1 - z - p / z**n + q / z**(n + 1)
    if not (q > 0 and p > q and -1 + n * p / zp**(n + 1) - (n + 1) * q / zp**(n + 2) > 0): return None
    mu = p - q; a = mp.sqrt(q / mu); lo, hi = zp * (1 + mp.mpf(10)**-9), mp.mpf(1)
    if f(lo) <= 0: return None
    for _ in range(100):
        m = (lo + hi) / 2; lo, hi = (m, hi) if f(m) > 0 else (lo, m)
    def metric(r):
        z = r * r; h = 1 + q / z**(n + 1); Om = mu * a / (z**(n + 1) * h); ff = f(z)
        return -ff / h + z * h * Om**2, -z * h * Om, z * h, ff
    R = [mp.sqrt(v) for v in (zm, zp, lo)]
    return R, [mu * a / (v**(2 * n + 2) + q) for v in R], metric

def orbit(R, metric, sign):
    """circular null orbit: stationary point of the angular velocity; sign = +1 co-rotating (maximum), -1 counter-rotating (minimum)"""
    def om(r):
        tt, tp, pp, rr = metric(r); return (-tp + sign * mp.sqrt(abs(tp * tp - tt * pp))) / pp
    A, B = R[1], R[2]; W = lambda v: om(A + (B - A) * mp.sin(v)**2) * sign      # smooth also at the ends
    lo, hi = mp.mpf(0), mp.pi / 2; N = 24; vals = [W(hi * k / N) for k in range(N + 1)]
    peaks = [k for k in range(1, N) if vals[k] > vals[k - 1] and vals[k] >= vals[k + 1]]
    if not peaks: peaks = [1] if W(hi / N / 50) > W(hi - hi / N / 50) else [N - 1]                   # orbit very close to an end
    if len(peaks) != 1: return None
    k = peaks[0]; v0, v1, e = hi * (k - 1) / N, hi * (k + 1) / N, mp.mpf(10)**-14
    for _ in range(14):
        m1, m2 = v0 + (v1 - v0) * 2 / 5, v0 + (v1 - v0) * 3 / 5
        if W(m1) < W(m2): v0 = m1
        else: v1 = m2
    v = (v0 + v1) / 2
    for _ in range(5): f0, f1, f2 = W(v - e), W(v), W(v + e); v -= e * (f2 - f0) / (2 * (f2 - 2 * f1 + f0))
    r = A + (B - A) * mp.sin(v)**2; w = om(r)
    def F(r):                                            # (dr/dt)^2 for the null geodesics with p_t = -w, p_phi = 1
        tt, tp, pp, rr = metric(r); det = tt * pp - tp * tp
        return -rr * (pp * w * w + 2 * tp * w + tt) / det * (det / (-pp * w - tp))**2
    e = min(r - A, B - r) * mp.mpf(10)**-6
    return r, mp.sqrt((-F(r + 2 * e) + 16 * F(r + e) - 30 * F(r) + 16 * F(r - e) - F(r - 2 * e)) / (24 * e * e))

def kappa(R, Om, metric, i):
    """surface gravity from N = -|K|^2:  kappa^2 = g^rr (N')^2/(4N) at the horizon"""
    h = min(abs(R[i] - R[j]) for j in range(3) if j != i) * mp.mpf(10)**-12 * (-1 if i == 2 else 1)
    def N(r): tt, tp, pp, rr = metric(r); return -(tt + 2 * tp * Om[i] + pp * Om[i]**2)
    def k2(h): r = R[i] + h; e = h / 1000; d = (N(r + e) - N(r - e)) / (2 * e); return metric(r)[3] * d * d / (4 * N(r))
    return mp.sqrt(abs(k2(h)))

random.seed(20261223); tol = mp.mpf(10)**-9; f = lambda v: mp.nstr(v, 9)
holes = [(x, z) for x in (1e-4, .3, .9, .999) for z in (1.001, 1.5, 50)] + [(random.random(), 1 / random.random()) for _ in range(10)]
c = [0] * 5; big = [0, 0, 0, 0]
for x, z in holes:
    R, Om, g = kds(x, z); o, co = orbit(R, g, 1), orbit(R, g, -1); km, kp = kappa(R, Om, g, 0), kappa(R, Om, g, 1)
    if o is None or co is None: c[0] += 1; continue
    c[1] += not o[1] < kp * (1 - (o[0] - R[1])**2 / (3 * R[1]**2)) * (1 + tol); c[2] += not kp < R[0] / R[1] * km * (1 + tol); c[3] += co[1] > km
    big = [max(big[0], o[1] / kp), max(big[1], o[1] / km), max(big[2], kp * R[1] / (km * R[0])), max(big[3], co[1] / km)]
check(c[0] == 0, "Kerr-de Sitter: exactly one co-rotating and one counter-rotating orbit for each of %d black holes" % len(holes))
check(c[1] == 0 and big[0] < 1, "lambda < kappa_+ (1-(r_s-r_+)^2/(3r_+^2)); largest lambda/kappa_+ = %s, largest lambda/kappa_- = %s" % (f(big[0]), f(big[1])))
check(c[2] == 0, "kappa_+ < (r_-/r_+) kappa_- up to 1e-9; largest quotient of the two sides %s" % f(big[2]))
check(c[3] > 0, "control: for the counter-rotating orbit lambda > kappa_- in %d of these black holes, largest quotient %s" % (c[3], f(big[3])))
for n in (1, 2, 4, 8):
    m = 0; b = [0, 0, 0]; none = 0
    for x, y in [(x, y) for x in (.05, .6, .99) for y in (.02, .3)] + [(random.random(), random.random()) for _ in range(4)]:
        hole = mpds(n, x, y)
        if hole is None: continue
        R, Om, g = hole; o = orbit(R, g, 1)
        if o is None: none += 1; continue
        km, kp = kappa(R, Om, g, 0), kappa(R, Om, g, 1); m += 1; b = [max(b[0], o[1] / km), max(b[1], o[1] / kp), max(b[2], kp * R[1]**2 / (km * R[0]**2))]
    check(m > 4 and none == 0 and b[0] < 1 and b[1] < 1 and (n > 1 or b[2] < 1 + tol), "D = %d: %d black holes, largest lambda/kappa_- = %s, largest lambda/kappa_+ = %s%s" % (2 * n + 3, m, f(b[0]), f(b[1]), ", kappa_+ r_+^2/(kappa_- r_-^2) <= %s" % f(b[2]) if n == 1 else ""))
low = 9; pts = 0
for n in list(range(2, 40)) + [100]:
    for i in range(61):
        d = 10**(-4 + i / 15) / n; sg = 1 + d; Q = sum(j * sg**(n - j) for j in range(1, n + 1)) / n; q = math.sqrt(Q)
        if d * q > 1: break
        lhs = math.sqrt((n + 1) / 2) * sg**(n + .5) * (2 * q + 1 - d * Q); rhs = n * d * Q + n + 1 + q; low = min(low, (lhs - rhs) / (n * d * rhs)); pts += 1
check(low > 0, "inequality (38) at %d points, 2 <= n <= 100 (evidence, not a proof): smallest (left-right)/(n delta right) = %.4f" % (pts, low))
print("RESULT ALL CHECKS PASSED" if not bad else "RESULT %d FAILED" % bad)
