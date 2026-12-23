# Exact verification of the identities in the proof of Theorem 1 (Kerr-de Sitter, L = 1), of (20) and of (22), as identities between polynomials
# with rational coefficients. Names as in the paper: y = r_+/r_s, w^2 = y^2+2y, q = 1+y+Bw, A = ac/r_s^2, u = r_s^2/c^2, B^2 = 1+c^2.
# Controls: three wrong statements that must be rejected.
from poly import F, Poly, variables
bad = 0
def check(ok, text):
    global bad
    bad += not ok; print(("ok      " if ok else "FAILED  ") + text)
def same(p, q, text): check((p - q).iszero(), text)

r, s, a, c, y, B, q, x, om, M, rm, rp, rc = variables('r', 's', 'a', 'c', 'y', 'B', 'q', 'x', 'om', 'M', 'rm', 'rp', 'rc')
D = (r**2 + a**2) * (1 - r**2) - 2 * M * r
P = (r**2 - a * c)**2 - c**2 * D
Q4 = (1 + c**2) * r * (r - s)**2 * (r + 2 * s)
same(P - Q4, r**2 * (3 * (1 + c**2) * s**2 - 2 * a * c - c**2 + a**2 * c**2) + 2 * r * (M * c**2 - (1 + c**2) * s**3), "(10): double root at s = r_s")
same(((r**2 + a**2) * (r**2 - a * c)) * c**2 + a * c * (r**2 - a * c)**2, c * r**2 * (a + c) * (r**2 - a * c), "dt/dtau at the orbit, where Delta = (r^2-ac)^2/c^2")
# derivative of S^2 = B^2 (s-r)^2 r (r+2s) at r = y s:  S S' = B^2 s^3 (1-y)(1-2y-2y^2)
S2 = B**2 * (s - r)**2 * r * (r + 2 * s)
same(S2.diff('r').subs('r', y * s), 2 * B**2 * s**3 * (1 - y) * (1 - 2 * y - 2 * y**2), "S S' at r = y r_s")
W2 = y**2 + 2 * y; Bw = q - 1 - y; Aq = 1 - (1 - y) * q
same(y**2 - (1 - y) * Bw, Aq, "(12): A = 1-(1-y)q")
H = 2 * y * W2 + Bw * (2 * y**2 + 2 * y - 1)
same(H, (1 - y) + q * (2 * y**2 + 2 * y - 1), "H = (1-y) + q(2y^2+2y-1)")
half = (W2 + 3) / 2
T1 = 1 + q * (y**3 + 3 * y**2 + 2 * y - 2) / 2
T2 = 1 + q * (q * (y**2 + 2 * y + 3) - 3 * y - 5) / 2
same(H - q * half * y**2, (1 - y) * T1, "first bracket of (14) = (1-y) T1")
same(H - q * half * Aq, (1 - y) * T2, "second bracket of (14) = (1-y) T2")
same(y**4 - (1 - y)**2 * W2, y * (3 * y - 2), "(1-y)w < y^2 is y > 2/3")
same((1 - y)**2 + 2 * y**2 + 2 * y - 1, 3 * y**2, "bound (3): (1-y)H < 3y^2 when (1-y)q < 1")
same(3 * (y**2 + 2 * y + 3) - 3 * y - 5, 3 * y**2 + 3 * y + 4, "T2 > 1 for q >= 3")
# horizons: Delta = -(r-r_-)(r-r_+)(r-r_c)(r+r_-+r_++r_c)
t = rm + rp + rc; Df = -((r - rm) * (r - rp) * (r - rc) * (r + t))
co = lambda p, n: Poly({(0,) + k[1:]: v for k, v in p.d.items() if k[0] == n})
a2 = co(Df, 0); one_minus_a2 = co(Df, 2)
same(a2, rm * rp * (one_minus_a2 + rm * rp - (rm + rp)**2), "(15): a^2 = r_- r_+ (1-a^2 + r_- r_+ - (r_-+r_+)^2)")
N = (rc - r) * (r + t)
same(Df.diff('r').subs('r', rp), (rp - rm) * N.subs('r', rp), "Delta'(r_+) = (r_+-r_-) N(r_+)")
same(Df.diff('r').subs('r', rm), -(rp - rm) * N.subs('r', rm), "Delta'(r_-) = -(r_+-r_-) N(r_-)")
same(N.diff('r'), -(2 * r + rm + rp), "N decreases")
same((rm**2 + rm * rp) * rp, rm * (rp**2 + rm * rp), "(r_-^2+a^2)/(r_+^2+a^2) = r_-/r_+ at a^2 = r_- r_+")
# modes
same((a * c + x**2 * om)**2 - c**2 * (a**2 - x**2) * (1 + x**2), x**2 * (2 * a * c * om + om**2 * x**2 + c**2 * (1 - a**2 + x**2)), "(20): the angular potential, c = m - a omega")
g = s**2 - a * c
same(c * g * (s**2 + a**2) + a * g * g, g * s**2 * (a + c), "solvability condition at r_s: g(r^2+a^2)+ac Delta = g r_s^2 b/c")
# controls
z = H - q * half * y**2 - (1 - y) * (T1 + q * y / 100)
check(not z.iszero(), "control 1: a changed T1 is rejected")
check(not (P - Q4 - r**2 * (2 * (1 + c**2) * s**2 - 2 * a * c - c**2 + a**2 * c**2) - 2 * r * (M * c**2 - (1 + c**2) * s**3)).iszero(), "control 2: 2B^2 instead of 3B^2 in (10) is rejected")
check(not (a2 - rm * rp * (one_minus_a2 + rm * rp + (rm + rp)**2)).iszero(), "control 3: a wrong sign in (15) is rejected")
print("RESULT ALL CHECKS PASSED" if not bad else "RESULT %d FAILED" % bad)
