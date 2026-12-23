# Theorem 5, D = 2n+3, equal spins. Exact arithmetic, standard library only.
# (1) The rational identities of Section 5 at random rational points (sigma, Y) for n = 1..9.
# (2) The certificate for inequality (35) and all n >= 2: after the substitutions of the paper the difference of the two sides is a polynomial
#     in delta (and k = n-4) all of whose coefficients are positive.
# Controls: a wrong identity, and the same certificate for a wrong inequality, must be rejected.
import random
from poly import F, Poly, variables
bad = 0
def check(ok, text):
    global bad
    bad += not ok; print(("ok      " if ok else "FAILED  ") + text)

# (1)
random.seed(5); fails = 0; control = 0; points = 0
for n in range(1, 10):
    for _ in range(40):
        sg = 1 + F(random.randint(1, 400), random.randint(1, 200)); d = sg - 1; Y = F(random.randint(1, 300), random.randint(1, 100)); points += 1
        Q = sum(j * sg**(n - j) for j in range(1, n + 1)) / n; E = sum(sg**j for j in range(n + 1))
        A = (1 + d * Y) / sg**(n + 1); B2 = Y * Y / Q - n * (1 + d * Y)**2 / sg**(n + 1)
        fails += n * d * d * Q != sg**(n + 1) - (n + 1) * sg + n                       # V at the inner horizon
        fails += n * d * Q != E - n - 1
        fails += 1 - A != d * (E - Y) / sg**(n + 1)
        hB2 = B2 + n * A * A * sg**(n + 1); fails += Y * Y != Q * hB2                  # definition of Y
        # derivative of (1-A s^(n+1))^2 - h V in s = (r_s/r)^2 at the inner horizon
        dF = (n + 1) * (2 * d * Y * A * sg**n - n * A * A * sg**n * d * d * Q - hB2 * (sg**n - 1) / n)
        br = 2 * Q * Y - Y * Y + d * Q * Q * B2
        fails += dF * sg * Q != (n + 1) * d * br; control += dF * sg * Q != (n + 1) * d * (br + Y / 10)
        BE = E * E / Q - n * (1 + d * E)**2 / sg**(n + 1)                              # end point Y = E
        fails += n * d * (2 * Q * E - E * E + d * Q * Q * BE) != sg * (E * E - (n + 1)**2 * sg**n)
        # outer horizon: y in place of -Y
        A = (1 - d * Y) / sg**(n + 1); B2 = Y * Y / Q - n * (1 - d * Y)**2 / sg**(n + 1); hB2 = B2 + n * A * A * sg**(n + 1)
        dF = (n + 1) * (-2 * d * Y * A * sg**n - n * A * A * sg**n * d * d * Q - hB2 * (sg**n - 1) / n)
        fails += -dF * sg * Q != (n + 1) * d * (2 * Q * Y + Y * Y - d * Q * Q * B2)
check(fails == 0, "identities of Section 5 at %d rational points" % points)
check(control == points, "control 1: a changed identity fails at every point")

# (2)
k, mu, d = variables('k', 'mu', 'd')
def L(n, S, slope=2):
    """left minus right side of (35); mu^2 = n(n+1)/2, S = lower bound of sigma^(n/2)"""
    m2 = n * (n + 1) / 2; t = 1 + (n - 1) * d / 3
    return (t * (n + mu * S * (slope + (n + 2) * d))**2 - (2 * mu + n * S)**2 * (1 + (n + 1) * d + m2 * d * d * t)).reduce('mu', m2)
def certificate(p, low, high):
    """replace mu by its lower bound where the coefficient (a polynomial in k) is positive and by its upper bound where it is negative.
       Returns the resulting coefficients, or None if a coefficient of mu has no sign."""
    rows = {}; out = Poly()
    for (i, j, e), v in p.d.items(): rows.setdefault((j, e), {})[i] = v
    for (j, e), row in rows.items():
        q = Poly({(i, 0, 0): v for i, v in row.items()})
        if j:
            if all(v > 0 for v in row.values()): q = q * low
            elif all(v < 0 for v in row.values()): q = q * high
            else: return None
        out = out + q * d**e
    return out
def positive(p): return p is not None and bool(p.d) and all(v > 0 for v in p.d.values()) and min(e[2] for e in p.d) >= 1
for n, lo, hi in ((2, F(1732, 1000), F(1733, 1000)), (3, F(2449, 1000), F(2450, 1000))):
    assert lo**2 < F(n * (n + 1), 2) < hi**2
    p = certificate(L(Poly.of(n), 1 + Poly.of(n) * d / 2), lo, hi)
    check(positive(p), "n = %d: the coefficients of delta^1..delta^%d are positive (%d terms)" % (n, max(e[2] for e in p.d), len(p.d)))
n = k + 4; lo, hi = F(7071, 10000), F(7072, 10000); assert 2 * lo**2 < 1 < 2 * hi**2     # n/sqrt2 < mu < (n+1/2)/sqrt2
S = 1 + n * d / 2 + n * (n - 2) * d * d / 8
p = certificate(L(n, S), n * lo, (n + F(1, 2)) * hi)
check(positive(p), "all n >= 4: %d coefficients of k^i delta^j, all positive, smallest %s" % (len(p.d), min(p.d.values()) if p else '-'))
z = certificate(L(n, S, slope=F(3, 2)), n * lo, (n + F(1, 2)) * hi)
check(not positive(z), "control 2: with 3/2 instead of 2 in (35) the certificate is rejected")
print("RESULT ALL CHECKS PASSED" if not bad else "RESULT %d FAILED" % bad)
