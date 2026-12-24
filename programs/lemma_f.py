# Floating point test of the identity of Lemma 9 without spherical symmetry (the error term is not zero).
# g = f^2 dv^2 + a^2 dth^2 + b^2 dph^2 with explicit f, a, b depending on (v,th). Put V := H/A'(v). Then H = lambda V with lambda = A' and
# int f V dA = 1 hold automatically. The derivative of  -psi P + (1/2)(B/A^2)(G - v G')  must be the integrand on the right of the identity.
import sys
import numpy as np, sympy as sp
v, t, p = sp.symbols('v t p'); D = sp.diff; Q = sp.Rational; co = sp.cos(t); s2 = sp.sin(t)**2; bad = 0
def check(name, ok):
    global bad
    ok = bool(ok); bad += (not ok); print(('OK      ' if ok else 'FAILED  ') + name)
f = 1 + co/5 + v*co**2/7
e = v/3 - v**2/40 + (v/9 + v**2/20)*co + v*co**3/30
a = sp.exp(e); b = sp.exp(e + (v/10 + Q(1, 12))*s2*(1 + co/3))*sp.sin(t)
H = D(a*b, v)/(a*b*f)
Y = [v, t, p]; g = [f**2, a**2, b**2]; N = range(3)
Ga = [[[((D(g[i], Y[k]) if i == j else 0) + (D(g[i], Y[j]) if i == k else 0) - (D(g[j], Y[i]) if j == k else 0))/(2*g[i]) for k in N] for j in N] for i in N]
def ric(j, k):
    return sum(D(Ga[i][j][k], Y[i]) - D(Ga[i][j][i], Y[k]) + sum(Ga[i][i][d]*Ga[d][j][k] - Ga[i][k][d]*Ga[d][j][i] for d in N) for i in N)
R = [ric(i, i)/g[i] for i in N]
# V = w/lam. Second derivatives of V in terms of the values w, w_v, w_t, w_vv, w_tt and lam, lam', lam''
w, wv, wt, wvv, wtt, l0, l1, l2 = sp.symbols('w wv wt wvv wtt l0 l1 l2')
V = w/l0; Vv = wv/l0 - w*l1/l0**2; Vt = wt/l0; Vtt = wtt/l0
Vvv = wvv/l0 - 2*wv*l1/l0**2 - w*l2/l0**2 + 2*w*l1**2/l0**3
d1 = [Vv, Vt, 0]; d2 = [Vvv, Vtt, 0]
hs = [(d2[i] - sum(Ga[d][i][i]*d1[d] for d in N))/g[i] for i in N]
trS = V*(R[1] + R[2]) - hs[1] - hs[2] + 2*sum(hs)
K = -D(D(b, t)/a, t)/(a*b)
jets = (w, wv, wt, wvv, wtt, l0, l1, l2)
F1 = sp.lambdify((v, t) + jets, [trS, Vv/f, Vt, V], 'numpy', cse=True)
F2 = sp.lambdify((v, t), [f, a, b, K, D(f, t)], 'numpy', cse=True)
F3 = sp.lambdify((v, t), [H, D(H, v), D(H, t), D(H, v, 2), D(H, t, 2)], 'numpy', cse=True)
F4 = sp.lambdify((v, t), [a*b, D(a*b, v), D(a*b, v, 2), D(a*b, v, 3)], 'numpy', cse=True)
x, wg = np.polynomial.legendre.leggauss(60); T = (x + 1)*np.pi/2; wg = wg*np.pi/2*2*np.pi
full = lambda q: np.broadcast_to(np.asarray(q, dtype=float), T.shape)
I = lambda y: float(np.sum(wg*full(y)))
def data(v0):
    A, L, L1, L2 = [I(q) for q in F4(v0, T)]
    trs, Vn, Vth, VV = [full(q) for q in F1(v0, T, *[full(q) for q in F3(v0, T)], L, L1, L2)]
    ff, aa, bb, KK, ft = [full(q) for q in F2(v0, T)]; dA = aa*bb; HH = L*VV
    G = A**1.5; G1 = 1.5*A**.5*L; G2 = 1.5*(A**.5*L1 + L*L/(2*A**.5)); psi = v0/G; psi1 = (G - v0*G1)/G**2
    B = I(VV*VV*dA); P = I((Vn - HH*VV/2)*dA); u = A*ff*VV - 1
    left = -psi*P + .5*B/A**2*(G - v0*G1)
    err = psi*I((u*(KK - 4*np.pi/A)/A + ft*Vth/aa**2)*dA) + psi1*I(u*(Vn + L*VV*VV/2)*dA)
    ma = -.5*psi*I(ff*trs*dA)
    right = 4*np.pi*v0*G**(-5/3) + ma - .5*B/A**2*v0*G2 + err
    return left, right, err, ma, I(ff*VV*dA), I(KK*dA)/(4*np.pi)
for v0 in (0.7, 1.3):
    h = 1e-3
    d = (8*(data(v0 + h)[0] - data(v0 - h)[0]) - (data(v0 + 2*h)[0] - data(v0 - 2*h)[0]))/(12*h)
    left, right, err, ma, one, gb = data(v0)
    print('v = %.1f: derivative %.12f, integrand %.12f, error part %.3e, matter part %.3e' % (v0, d, right, err, ma))
    check('int f V dA = 1 and Gauss-Bonnet', abs(one - 1) < 1e-9 and abs(gb - 1) < 1e-9)
    check('identity of Lemma 9', abs(d - right) < 1e-8)
    check('control: without the error part it is rejected', abs(d - right + err) > 1e-6)
    check('control: without the matter part it is rejected', abs(d - right + ma) > 1e-6)
print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS WENT WRONG' % bad)
sys.exit(1 if bad else 0)
