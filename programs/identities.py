# Exact rational arithmetic at random points: div S = (1/2) V dR, and the evolution formulas behind the identity of Lemma 9,
# for metrics g = f^2 dv^2 + a^2 dth^2 + b^2 dph^2 and lapse V that are random polynomials of (v,th). Leaves v = const, normal nu = d_v/f.
import random, sys
import sympy as sp
v, th, ph = sp.symbols('v th ph'); X = [v, th, ph]; D = sp.diff; N = range(3); rnd = random.Random(5); bad = 0
def pol(c0):
    return c0 + sum(sp.Rational(rnd.randint(-9, 9), rnd.randint(5, 12))*v**i*th**j for i in range(4) for j in range(4) if 0 < i + j <= 3)
def run():
    f, a, b, V = [pol(2 + k) for k in range(4)]
    g = [f**2, a**2, b**2]
    Ga = [[[((D(g[i], X[k]) if i == j else 0) + (D(g[i], X[j]) if i == k else 0) - (D(g[j], X[i]) if j == k else 0))/(2*g[i]) for k in N] for j in N] for i in N]
    ric = lambda j, k: sum(D(Ga[i][j][k], X[i]) - D(Ga[i][j][i], X[k]) + sum(Ga[i][i][d]*Ga[d][j][k] - Ga[i][k][d]*Ga[d][j][i] for d in N) for i in N)
    Ric = [[ric(j, k) for k in N] for j in N]
    H2 = [[D(V, X[j], X[k]) - sum(Ga[d][j][k]*D(V, X[d]) for d in N) for k in N] for j in N]
    R = sum(Ric[i][i]/g[i] for i in N); LV = sum(H2[i][i]/g[i] for i in N)
    S = [[V*Ric[j][k] - H2[j][k] + (LV*g[j] if j == k else 0) for k in N] for j in N]
    pt = {v: sp.Rational(rnd.randint(-3, 3), 20), th: sp.Rational(rnd.randint(-3, 3), 20)}
    at = lambda e: sp.nsimplify(sp.sympify(e).subs(pt))
    div = [sum((D(S[i][k], X[i]) - sum(Ga[d][i][i]*S[d][k] + Ga[d][i][k]*S[i][d] for d in N))/g[i] for i in N) for k in N]
    H = (D(a, v)/a + D(b, v)/b)/f; Vn = D(V, v)/f; P = Vn - H*V/2
    lapF = lambda w: D(b/a*D(w, th), th)/(a*b)
    K = -D(D(b, th)/a, th)/(a*b)
    trS = S[1][1]/a**2 + S[2][2]/b**2
    k2 = (D(a, v)/(a*f))**2 + (D(b, v)/(b*f))**2
    # pointwise form of P' = int f[(1/2) tr S - V K + Lap V]: the two sides differ by divergences on the leaf, written out here
    ev = D(P*a*b, v)/(a*b) - (f*(trS/2 - lapF(V)/2 - V*K) - D(f, th)*D(V, th)/a**2 + V*lapF(f)/2)
    return dict(div=all(at(div[k] - V*D(R, X[k])/2) == 0 for k in N), ctl_div=any(at(div[k] - V*D(R, X[k])) != 0 for k in N),
                ev=at(ev) == 0, ctl_ev=at(ev + V*K*f) != 0,
                dH=at(D(H, v) + lapF(f) + (k2 + Ric[0][0]/f**2)*f) == 0,
                Snn=at(S[0][0]/f**2 - (V*Ric[0][0]/f**2 + lapF(V) + H*Vn)) == 0,
                gauss=at(R - 2*Ric[0][0]/f**2 - (2*K - H**2 + k2)) == 0)
names = dict(div='div S = (1/2) V dR', ctl_div='control: div S = V dR is rejected', ev='evolution of (d_nu V - HV/2) dA', ctl_ev='control: without the term with K it is rejected',
             dH='evolution of H', Snn='formula for S(nu,nu)', gauss='Gauss equation')
for n in range(3):
    for k, ok in run().items():
        bad += (not ok); print(('OK      ' if ok else 'FAILED  ') + 'metric %d: ' % (n + 1) + names[k])
print('RESULT ALL CHECKS PASSED' if bad == 0 else 'RESULT %d CHECKS WENT WRONG' % bad)
sys.exit(1 if bad else 0)
