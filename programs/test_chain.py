"""Floating point test of the steps in the proof of Theorem 1 (units r_+ = 1), l = 3 and 5, lambda up to 1/2. Not a proof.
Tested at each point: b(r_b) <= 0 (step R), |b(r_a)| against its bound (step L), w(|J^U|+|J^D|) against its bound (step E)."""
import sys, math, cmath, time
from radial import *
t0 = time.time(); BAD = []

def geo(b):
    a, c = b.rm, b.rc; x0 = (1+a)/2; q = (1-a)/2; d = c-x0; P0 = (4*x0+d)*d*b.Lam/3
    rho = min(d, 1)/4; wb = math.acosh(rho/q)
    return dict(x0=x0, q=q, d=d, P0=P0, rho=rho, wb=wb, wa=wb-.25, k0=P0*q, rb=x0+rho, mu=math.sqrt(4/3)*(x0+rho)**2)

def psi(b, w, l, m):
    th = theta(b, w); do, dc = th*min(b.rp-b.rm, b.rc-b.rp), th*min(b.rc-b.rp, b.rc)
    y, dy = series(b, w, l, m, b.rc, +1, -dc); start = b.rc-dc
    z, dz = go(b, w, l, m, [start, b.rp+do], y, dy); cp, cm = split(b, w, l, m, b.rp, do, z, dz)
    return start, y/cp, dy/cp, 1/cp

def bh(b, r, y, dy): return (y.conjugate()*dy).real*b.F(r)

def test(b, l, m, lams):
    g = geo(b); LL = l*(l+1); n = math.sqrt((LL+m*g['x0']**2)/g['P0']); assert b.kp < g['k0'] < b.km
    for lam in lams:
        nu = lam*n/g['mu']; w = nu*g['k0']; st, y, dy, Tr = psi(b, w, l, m)
        ra, rb = g['x0']+g['q']*math.cosh(g['wa']), g['rb']
        yb, dyb = go(b, w, l, m, [st, rb], y, dy); ya, dya = go(b, w, l, m, [rb, ra], yb, dyb)
        Bb, Ba = bh(b, rb, yb, dyb), bh(b, ra, ya, dya); sa = math.sinh(g['wa'])
        S = n*(math.acosh(math.cosh(g['wa'])/math.sqrt(1+lam*lam))-lam*math.atan(math.sqrt(sa**2-lam*lam)/(lam*math.cosh(g['wa']))))
        assert S >= n*(g['wa']-math.pi/2*lam)-1e-9
        bnd = 8*math.e**2*g['rb']**4*w*nu*math.exp(-2*S); J = []
        for s in (1, -1):
            path = [g['x0']+g['q']*cmath.cosh(g['wb']+1j*s*math.pi*k/12) for k in range(13)]
            path[0], path[-1] = complex(rb), complex(g['x0']-g['rho'])
            z, dz = go(b, w, l, m, path, yb, dyb); J.append((z.conjugate()*dz).imag*b.F(path[-1].real)/w)
        h = g['rho']*(4*g['x0']+g['rho'])/(g['d']*(4*g['x0']+g['d']))
        de = h/(1-h)+m*g['rho']*(2*g['x0']+g['rho'])/(LL+m*g['x0']**2); eta = (lam/sa)**2
        Jb = 1/n/math.tanh(g['wa'])**2*math.exp(math.pi*n*(de+lam**2/sa**2))*4/(1-eta)*bnd
        Js = w*(abs(J[0])+abs(J[1])); ok = Bb <= 0 and Ba <= 0 and -Ba <= bnd and Js <= Jb
        print('  l %d lam %.3f nu %.3f tau %.1e  b(r_b) %.2e  |b(r_a)| %.2e <= %.2e  w(|JU|+|JD|) %.2e <= %.2e %s' % (l, lam, nu, abs(Tr)**2, Bb, -Ba, bnd, Js, Jb, 'ok' if ok else 'VIOLATION'))
        if not ok: BAD.append(1)

holes = [(.95, 1., 2., 0.), (.95, 1., 2., .5), (.98, 1., 1.15, 0.), (.985, 1., 5., .05), (.945, 1., 1.6, 0.), (.999, 1., 1.2, 1.), (.9995, 1., 20., .005)]
for a, p, c, m in holes:
    b = Hole(a, p, c); print('hole', a, p, c, 'm', m, 'k_c/k_-/(c+1/c) = %.3f (hypothesis: >= 2)' % (b.kc/b.km/(c+1/c)))
    for l in (3, 5): test(b, l, m, [.02, .1, .25, .5])
print('RESULT test_chain:', 'VIOLATION' if BAD else 'every inequality holds at the sampled points', '%.1f s' % (time.time()-t0))
sys.exit(len(BAD) > 0)
