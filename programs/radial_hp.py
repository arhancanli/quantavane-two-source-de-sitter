"""Radial scattering on a Reissner-Nordstrom-de Sitter hole with several hundred bits (python-flint). High precision floating point, NO
enclosure: only midpoints are kept, because ball radii explode in the Taylor recurrence. Errors are judged by a second run with more bits
and more terms.  chi = psi/r solves F(F chi')' + (w^2 r^4 - F(l(l+1)+m r^2)) chi = 0.
Why not double precision: at a distance 0.4 (r_+ - r_-) from r_+ both solutions exp(+-i w r*) have grown by about exp(1.2 n), n = sqrt(L/P0),
and their Wronskian is smaller than the products by exp(-2.4 n). For n > 15 that is below 1e-16. Here the splitting point moves to a distance
(r_+ - r_-)/(1+n^2) of the horizon, and the working precision is several hundred bits.
Number of terms: the series at a horizon contain |x|^(i w/2k); for w/k_- near 90 they need far more than 72 terms, and more bits do not help.
So 160 terms are the default, and every solution is tested with the exact laws |T|^2+|R|^2 = 1 and |T_2|^2-|R_2|^2 = 1 (class Lost)."""
import cmath, math
from flint import arb, acb, ctx

class Hole:
    def __init__(s, rm, rp, rc):                             # the doubles are taken as exact numbers
        s.rm, s.rp, s.rc = rm, rp, rc; A = [arb(rm), arb(rp), arb(rc)]; s.ro = float(-(rm+rp+rc))
        s.D = A[0]**2+A[1]**2+A[2]**2+A[0]*A[1]+A[0]*A[2]+A[1]*A[2]; s.lam3 = 1/s.D
        s.R = [-(A[0]+A[1]+A[2])]+A; s.dbl = [s.ro, rm, rp, rc]
        s.f1 = {}
        for q, x in ((rm, A[0]), (rp, A[1]), (rc, A[2])):
            v = -s.lam3
            for u in s.R:
                if not (u-x).is_zero(): v *= x-u
            s.f1[q] = v/(x*x)
        s.kmB, s.kpB, s.kcB = (abs(s.f1[q])/2 for q in (rm, rp, rc)); s.km, s.kp, s.kc = (float(v.mid()) for v in (s.kmB, s.kpB, s.kcB))
        s.x0 = (rm+rp)/2; s.q = (rp-rm)/2; s.d = rc-s.x0; s.P0 = s.d*(3*s.x0+rc)*float(s.lam3.mid())
        s.rho = min(s.d, 1.0)/4
    def F(s, r):
        v = -s.lam3
        for u in s.R: v = v*(r-u)
        return v

def mul(A, B):
    C = [acb(0)]*(len(A)+len(B)-1)
    for i, a in enumerate(A):
        for j, b in enumerate(B): C[i+j] += a*b
    return C

def local(b, w, l, m, a):
    F = [acb(-b.lam3)]
    for q in b.R: F = mul(F, [a-q, acb(1)])
    r2 = [a*a, 2*a, acb(1)]; r4 = mul(r2, r2); G = [acb(0)]*7
    for i, c in enumerate(mul(F, [l*(l+1)+m*r2[0], m*r2[1], acb(m)])): G[i] -= c
    for i, c in enumerate(r4): G[i] += w*w*c
    return mul(F, F), mul(F, [i*F[i] for i in range(1, 5)]), G

class Lost(ArithmeticError): pass

class Solver:
    def __init__(s, b, w, l, m, NT=160, th=0.35, tol=1e-12):
        s.b, s.w, s.l, s.m, s.NT, s.th, s.tol = b, arb(w), l, arb(m), NT, th, tol
        s.n = math.sqrt((l*(l+1)+m*b.x0**2)/b.P0); s.wf = w
        s.dz = (b.rp-b.rm)/(1+s.n**2) if l else (b.rp-b.rm)*0.3
    def step(s, a, y, dy, h):
        A, B, C = local(s.b, s.w, s.l, s.m, a); c = [y, dy]; NT = s.NT
        for n in range(NT-2):
            t = acb(0)
            for j in range(1, min(8, n)+1): t += A[j]*c[n+2-j]*((n+2-j)*(n+1-j))
            for j in range(0, min(7, n)+1): t += B[j]*c[n+1-j]*(n+1-j)
            for j in range(0, min(6, n)+1): t += C[j]*c[n-j]
            c.append((-t/(A[0]*((n+2)*(n+1)))).mid())
        v = d = acb(0)
        for k in range(NT-1, 0, -1): v = v*h+c[k]; d = d*h+k*c[k]
        return (v*h+c[0]).mid(), d.mid()
    def go(s, path, y, dy):
        a = complex(path[0]); th = s.th
        for q in path[1:]:
            q = complex(q)
            while a != q:
                R = min(abs(a-u) for u in s.b.dbl); d = q-a; new = q if abs(d) <= th*R else a+d/abs(d)*th*R
                y, dy = s.step(acb(a), y, dy, acb(new)-acb(a)); a = new
        return y, dy
    def series(s, q, sg, r):
        """solution (1/q) exp(i sg w r*) of the horizon q, value and derivative at the double r"""
        b, w = s.b, s.w; al = acb(0, 1)*sg*w/b.f1[q]; A, B, C = local(b, w, s.l, s.m, acb(q)); c = [acb(1)]; x = arb(r)-arb(q)
        for n in range(1, s.NT):
            t = acb(0)
            for j in range(1, min(n, 7)+1):
                e = n-j+al
                if j+2 < len(A): t += A[j+2]*e*(e-1)*c[n-j]
                if j+1 < len(B): t += B[j+1]*e*c[n-j]
                if j < len(C): t += C[j]*c[n-j]
            e = n+al; c.append((-t/(A[2]*e*(e-1)+B[1]*e+C[0])).mid())
        ph = arb(0)
        for u, ud in zip(b.R, b.dbl):
            if ud != q: ph += abs(arb(q)-u).log()/s.fpr(u, ud)
        pw = (acb(0, 1)*sg*w*ph+al*abs(x).log()).exp()/q; v = d = acb(0)
        for k in range(s.NT-1, -1, -1): v = v*x+c[k]; d = d*x+(k+al)*c[k]
        return (v*pw).mid(), (d*pw/x).mid()
    def fpr(s, u, ud):
        if ud in s.b.f1: return s.b.f1[ud]
        v = -s.b.lam3
        for z in s.b.R:
            if not (z-u).is_zero(): v *= u-z
        return v/(u*u)
    def split(s, q, r, y, dy):
        u, du = s.series(q, +1, r); v, dv = s.series(q, -1, r); D = u*dv-du*v
        return ((y*dv-dy*v)/D).mid(), ((u*dy-du*y)/D).mid()
    def law(s, x, name):
        d = abs(float((x-1).mid())); s.defect = max(getattr(s, 'defect', 0.0), d)
        if not d < s.tol: raise Lost('%s violated by %.1e: r_- %g r_c %g l %d w %.6g, %d terms' % (name, d, s.b.rm, s.b.rc, s.l, s.wf, s.NT))
    def exterior(s, stops=()):
        """T, R and psi = T u_c^+ (value, derivative) at the given points, which must decrease from r_c to r_+"""
        b = s.b; a = b.rc-s.th*min(b.rc-b.rp, b.rc); y, dy = s.series(b.rc, +1, a); out = []
        for r in stops:
            if r > a: y1, d1 = s.series(b.rc, +1, r); out.append((y1, d1)); continue
            y, dy = s.go([a, r], y, dy); a = r; out.append((y, dy))
        e = b.rp+s.dz; y, dy = s.go([a, e], y, dy); cp, cm = s.split(b.rp, e, y, dy)
        s.law((1+abs(cm)**2)/abs(cp)**2, '|T|^2+|R|^2 = 1'); return 1/cp, cm/cp, [(y/cp, d/cp) for y, d in out]
    def interior(s):
        b = s.b; g = b.rp-b.rm; i, e = b.rp-s.th*g, b.rm+s.th*g
        z, dz = s.series(b.rp, -1, i); z, dz = s.go([i, e], z, dz); R2, T2 = s.split(b.rm, e, z, dz)
        s.law(abs(T2)**2-abs(R2)**2, '|T_2|^2-|R_2|^2 = 1'); return T2, R2
    def fluxes(s, y, dy, wb):
        """w J^U, w J^D at x0 - q cosh(wb) from psi at x0 + q cosh(wb), along the half ellipses"""
        b = s.b; out = []; r2, r1 = b.x0+b.q*math.cosh(wb), b.x0-b.q*math.cosh(wb)
        for sg in (1, -1):
            path = [b.x0+b.q*cmath.cosh(wb+1j*sg*math.pi*k/12) for k in range(13)]; path[0], path[-1] = complex(r2), complex(r1)
            z, dz = s.go(path, y, dy); out.append((z.conjugate()*dz).imag*b.F(arb(r1)))
        return out

def f(x): return float(x.mid())
