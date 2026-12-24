# NUMERICAL (floating point, proves nothing): single Lorentzian 10j symbols at arbitrary labels.
#   T = (2 pi^2)^-4 4 pi int_0^inf sinh^2 r K_{p12}(r) G(r) dr,   G(r) = Tr M_3 M_4 M_5,
#   M_j = 4 pi int K_{p1j}(x_1,x) K_{p2j}(x_2,x) f^c_l f^c'_l' Y_lm Y_l'm dx, where c, c' are the two outer labels at node j.
# The centre of the spherical harmonics may lie anywhere between x_1 (0) and x_2 (1); the result must not depend on it. This is the test of the cutoff in l.
# usage: symbols.py MODE L     MODE = controls | thm1 | strict | closed
import sys, numpy as np
from numpy.polynomial.legendre import leggauss
PI = np.pi

def radial(c, L, d, nt=90):
    # f_l^c(d) = phase * (1/(2 sinh d)) int_{-d}^{d} e^{-icu} P_l((cosh d - e^u)/sinh d) du, phase = prod_{k<=l} (k-ic)/|k-ic|. No recurrence in l for f.
    x, w = leggauss(nt); u = d[:, None]*x; t = np.clip((np.cosh(d)[:, None] - np.exp(u))/np.sinh(d)[:, None], -1, 1)
    g = (d/(2*np.sinh(d)))[:, None]*w*np.exp(-1j*c*u); a = np.ones_like(t); b = t; ph = 1.+0j; out = np.zeros((L+1, len(d)))
    for l in range(L+1):
        if l: ph *= (l-1j*c)/abs(l-1j*c)
        out[l] = (ph*(g*a).sum(1)).real; a, b = b, ((2*l+3)*t*b - (l+1)*a)/(l+2)
    return out

def ylm(L, x):                   # normalised associated Legendre functions, 2 pi int Y^2 dx = 1
    res = []; s = np.sqrt(1-x*x); pmm = np.full_like(x, np.sqrt(1/(4*PI)))
    for m in range(L+1):
        if m: pmm = pmm*s*np.sqrt((2*m+1)/(2*m))
        P = [pmm]
        if m < L: P.append(np.sqrt(2*m+3)*x*pmm)
        for l in range(m+2, L+1): P.append(np.sqrt((4*l*l-1)/(l*l-m*m))*(x*P[-1] - np.sqrt(((l-1)**2-m*m)/(4*(l-1)**2-1))*P[-2]))
        res.append(np.array(P))
    return res

def K(p, r):
    return np.sin(p*r)/(p*np.sinh(r))

def symbol(p12, p1, p2, p34, p35, p45, L, centre, rmax=9., hr=.15, hd=.06, dmax=11., ns=56):
    p12, p34, p35, p45 = [max(v, 1e-5) for v in (p12, p34, p35, p45)]
    x, w = leggauss(ns); Y = ylm(L, x); d = hd*np.arange(1, int(dmax/hd)+1); D = d[:, None]
    f = {c: radial(c, L, d) for c in {p34, p35, p45}}; tot = 0.
    for r in hr*np.arange(1, int(rmax/hr)+1):
        s = centre*r; t = r - s
        d1 = np.arccosh(np.maximum(np.cosh(s)*np.cosh(D) - np.sinh(s)*np.sinh(D)*x, 1+1e-14))
        d2 = np.arccosh(np.maximum(np.cosh(t)*np.cosh(D) + np.sinh(t)*np.sinh(D)*x, 1+1e-14))
        W = {q: np.sinh(D)**2*K(q[0], d1)*K(q[1], d2)*w*hd*8*PI**2 for q in set(zip(p1, p2))}; G = 0.
        for m in range(L+1):
            y = Y[m]; n = len(y); yy = (y[:, None]*y[None]).reshape(n*n, -1).T
            A = {q: (v@yy).T.reshape(n, n, -1) for q, v in W.items()}
            M = [np.einsum('ijk,ik,jk->ij', A[p1[j], p2[j]], f[u][m:], f[v][m:]) for j, u, v in ((0, p35, p34), (1, p34, p45), (2, p45, p35))]
            g = np.trace(M[0]@M[1]@M[2])*(2 if m else 1); G += g
            if m > 3 and abs(g) < 1e-9*abs(G): break
        tot += hr*np.sinh(r)*np.sin(p12*r)/p12*G
    return (2*PI**2)**-4*4*PI*tot

def show(name, lab, L, centres=(0.5, 0.2)):
    v = [symbol(*lab, L, c, ns=72, rmax=8.) for c in centres]
    print('%-46s' % name, 'L=%d' % L, ' '.join('%.4e' % z for z in v), flush=True); return v

mode, L = sys.argv[1], int(sys.argv[2]); ok = True
if mode == 'controls':
    for q, ref in ((1., 9.526e-3), (2., 9.095e-6)):
        v = show('all labels %g (published %.3e, Monte Carlo)' % (q, ref), (q, (q,)*3, (q,)*3, q, q, q), L); ok &= max(abs(z/ref-1) for z in v) < .01
    print('RESULT symbols controls:', 'published values reproduced within 1 per cent' if ok else 'FAILED')
elif mode == 'thm1':            # labels of Theorem 1; the inequality 4 <= 1+0+0 fails at the nodes 3, 4, 5
    for p in (.5, 1., 2.): ok &= max(show('p12=%g; 4,4,4; 1,1,1; 0,0,0' % p, (p, (4.,)*3, (1.,)*3, 0., 0., 0.), L)) < 0
    ok &= min(show('control p12=4', (4., (4.,)*3, (1.,)*3, 0., 0., 0.), L)) > 0
    print('RESULT symbols thm1:', 'negative at p12 = 1/2, 1, 2 and positive at p12 = 4' if ok else 'FAILED')
elif mode == 'strict':           # all five tetrahedron inequalities strict; no Euclidean tetrahedron has the six labels among the nodes 1,3,4,5 as edge lengths
    for name, lab in (('p2j=0.5; p13=p45=6; p14=p15=p34=p35=3.5', (.5, (6., 3.5, 3.5), (.5,)*3, 3.5, 3.5, 6.)), ('p2j=1; p13=p45=7; p14=p15=p34=p35=4', (1., (7., 4., 4.), (1.,)*3, 4., 4., 7.)),
                      ('4.5; 6.8,6.8,6.8; 2,2,2; 2.5,2.5,2.5', (4.5, (6.8,)*3, (2.,)*3, 2.5, 2.5, 2.5))):
        v = show(name, lab, L); ok &= max(v) < 0 and abs(v[0]/v[1]-1) < .05
    print('RESULT symbols strict:', 'three strict label sets negative, two centres agree within 5 per cent' if ok else 'FAILED')
elif mode == 'closed':           # control: the same family where the Euclidean tetrahedron exists (l^2 > D^2/2)
    for q, D, l in ((.5, 6., 5.), (1., 6., 6.)):
        ok &= min(show('p2j=%g; p13=p45=%g; p14=p15=p34=p35=%g' % (q, D, l), (q, (D, l, l), (q,)*3, l, l, D), L)) > 0
    print('RESULT symbols closed:', 'control sets positive' if ok else 'FAILED')
sys.exit(0 if ok else 1)
