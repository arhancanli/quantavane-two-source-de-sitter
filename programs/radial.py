"""Radial scattering for a free scalar field on a Reissner-Nordstrom-de Sitter black hole (double precision, no error bounds).
F (F p')' + (w^2 r^4 - F (l(l+1) + m r^2)) p = 0,  F = r^2 f = -(Lam/3)(r-ro)(r-rm)(r-rp)(r-rc),  p = R/r.
Taylor steps in the complex r-plane; local polynomials are built from the four factors, so nothing cancels near a horizon."""
import cmath, math
import numpy as np

NT = 64

class Hole:
    def __init__(s, rm, rp, rc):
        s.rm, s.rp, s.rc, s.ro = rm, rp, rc, -(rm+rp+rc)
        s.Lam = 3.0/(rm*rm+rp*rp+rc*rc+rm*rp+rm*rc+rp*rc)
        s.roots = [s.ro, rm, rp, rc]
        P = [1.0]
        for q in s.roots: P = mul(P, [-q, 1.0])
        s.M, s.Q = P[1]*s.Lam/6, math.sqrt(-P[0]*s.Lam/3)
        s.fp = {q: s.dF(q)/(q*q) for q in s.roots}          # f'(q) = F'(q)/q^2
        s.km, s.kp, s.kc = (abs(s.fp[q])/2 for q in (rm, rp, rc))
        s.kmin = min(s.km, s.kp, s.kc)
    def dF(s, q):
        v = -s.Lam/3
        for u in s.roots:
            if u != q: v *= q-u
        return v
    def F(s, r):
        v = -s.Lam/3
        for u in s.roots: v *= r-u
        return v

def from_charge(Lam, Q, M=1.0):
    """hole with given Lam, Q, M; None if there is no hole with three horizons"""
    r = np.roots([-Lam/3, 0, 1, -2*M, Q*Q])
    if max(abs(r.imag)) > 1e-9: return None
    r = sorted(r.real); g = lambda x: -Lam/3*x**4+x*x-2*M*x+Q*Q; h = lambda x: -4*Lam/3*x**3+2*x-2*M
    for _ in range(3): r = [x-g(x)/h(x) for x in r]
    return Hole(r[1], r[2], r[3])

def extremal_charge(Lam):
    """M = 1: r_- = r_+ = r0 with r0 (1 - 2 Lam r0^2/3) = 1 (smaller root), Q^2 = r0^2 (1 - Lam r0^2)"""
    r = 1.0
    for _ in range(200): r = 1/(1-2*Lam*r*r/3)
    return r*math.sqrt(1-Lam*r*r)

def mul(A, B):
    C = [0.0]*(len(A)+len(B)-1)
    for i, a in enumerate(A):
        for j, b in enumerate(B): C[i+j] += a*b
    return C

def local(b, w, l, m, a):
    """coefficients in x = r-a of F^2, F F', w^2 r^4 - F (l(l+1) + m r^2)"""
    F = [-b.Lam/3]
    for q in b.roots: F = mul(F, [a-q, 1.0])
    r2 = [a*a, 2*a, 1.0]; r4 = mul(r2, r2)
    G = [0.0]*7
    for i, c in enumerate(mul(F, [l*(l+1)+m*r2[0], m*r2[1], m])): G[i] -= c
    for i, c in enumerate(r4): G[i] += w*w*c
    return mul(F, F), mul(F, [i*F[i] for i in range(1, 5)]), G

def theta(b, w):
    """step as a fraction of the distance to the nearest root; small when w/k is large, so that the series do not cancel"""
    return min(0.4, 5.0/(1.0+w/(2*b.kmin)))

def step(b, w, l, m, a, y, dy, h):
    A, B, C = local(b, w, l, m, a); c = [y, dy]
    for n in range(NT-2):
        t = 0
        for j in range(1, min(8, n)+1): t += A[j]*c[n+2-j]*(n+2-j)*(n+1-j)
        for j in range(0, min(7, n)+1): t += B[j]*c[n+1-j]*(n+1-j)
        for j in range(0, min(6, n)+1): t += C[j]*c[n-j]
        c.append(-t/(A[0]*(n+2)*(n+1)))
    v = d = 0
    for k in range(NT-1, 0, -1): v = v*h+c[k]; d = d*h+k*c[k]
    return v*h+c[0], d

def go(b, w, l, m, path, y, dy):
    a = path[0]; th = theta(b, w)
    for q in path[1:]:
        while a != q:
            R = min(abs(a-s) for s in b.roots); d = q-a
            h = d if abs(d) <= th*R else d/abs(d)*th*R
            y, dy = step(b, w, l, m, a, y, dy, h); a = q if h == d else a+h
    return y, dy

def series(b, w, l, m, q, sg, x):
    """solution equal to (1/q) exp(i sg w r*) at the horizon q, value and derivative at q+x"""
    al = 1j*sg*w/b.fp[q]; A, B, C = local(b, w, l, m, q); c = [1.0+0j]
    for n in range(1, NT):
        t = 0
        for j in range(1, n+1):
            s = n-j+al
            if j+2 < len(A): t += A[j+2]*s*(s-1)*c[n-j]
            if j+1 < len(B): t += B[j+1]*s*c[n-j]
            if j < len(C): t += C[j]*c[n-j]
            if j > 8: break
        s = n+al; c.append(-t/(A[2]*s*(s-1)+B[1]*s+C[0]))
    ph = sum(math.log(abs(q-u))/b.fp[u] for u in b.roots if u != q)
    pw = cmath.exp(1j*sg*w*ph+al*math.log(abs(x)))/q
    return sum(c[n]*x**n for n in range(NT))*pw, sum((n+al)*c[n]*x**(n-1) for n in range(NT))*pw

def split(b, w, l, m, q, x, y, dy):
    """coefficients of exp(+i w r*) and exp(-i w r*) at the horizon q"""
    u, du = series(b, w, l, m, q, +1, x); v, dv = series(b, w, l, m, q, -1, x); D = u*dv-du*v
    return (y*dv-dy*v)/D, (u*dy-du*y)/D

def scattering(b, w, l, m):
    th = theta(b, w); g = b.rp-b.rm
    do, dc = th*min(g, b.rc-b.rp), th*min(b.rc-b.rp, b.rc)
    y, dy = series(b, w, l, m, b.rc, +1, -dc); y, dy = go(b, w, l, m, [b.rc-dc, b.rp+do], y, dy)
    cp, cm = split(b, w, l, m, b.rp, do, y, dy); T, R = 1/cp, cm/cp
    di, dm = th*g, th*min(g, b.rm)
    z, dz = series(b, w, l, m, b.rp, -1, -di); z, dz = go(b, w, l, m, [b.rp-di, b.rm+dm], z, dz)
    R2, T2 = split(b, w, l, m, b.rm, dm, z, dz)
    return T, R, T2, R2, (y/cp, dy/cp, b.rp+do)

def coth(x): return 1.0 if x > 300 else 1/math.tanh(x)
def csch(x): return 0.0 if x > 300 else 1/math.sinh(x)
def bose(x): return 0.0 if x > 300 else 1/math.expm1(2*x)

def direct(b, w, S, flip=False):
    """n_l(w) as printed in the literature (arXiv 1912.06047, eq. 123; 2006.10991, eq. 14b). flip = wrong sign of the interference term (control)"""
    T, R, T2, R2, _ = S; p = math.pi*w; e = -2 if flip else 2
    return abs(T*T2)**2*coth(p/b.kc)+(abs(R*T2)**2+abs(R2)**2)*coth(p/b.kp)+e*csch(p/b.kp)*(R*T2*R2).real-coth(p/b.km)

def identity(b, w, l, m, S):
    """the same number from the fluxes of the exterior solution continued above and below both horizons to r < r_-"""
    T, R, T2, R2, (y, dy, r2) = S; p = math.pi*w; tau = abs(T)**2
    first = tau*(abs(T2)**2*coth(p/b.kc)-1-bose(p/b.kp)-bose(p/b.km))
    if p/b.kp+p/b.km > 600: return first
    r1 = 0.7*b.rm; c, rad, J = (r1+r2)/2, (r2-r1)/2, []
    for s in (1, -1):
        path = [c+rad*cmath.exp(1j*s*math.pi*k/12) for k in range(13)]; path[0], path[-1] = complex(r2), complex(r1)
        z, dz = go(b, w, l, m, path, y, dy); J.append((z.conjugate()*dz).imag*b.F(r1)/w)
    return first+(J[0]-J[1])*csch(p/b.kp)*csch(p/b.km)/4

def nodes(b, top, per):
    """Gauss-Legendre panels: [0,k], [k,2k], [2k,4k], ... with k = smallest surface gravity, up to top*max(k)"""
    x, g = np.polynomial.legendre.leggauss(per); a, c, W = 0.0, b.kmin, top*max(b.km, b.kc); out = []
    while a < W:
        c = min(c, W); out += [((c-a)/2*(u+1)+a, (c-a)/2*v) for u, v in zip(x, g)]; a, c = c, 2*c
    return out
