# Theorem 1, program 1: residues.  Labels p13=p14=p15=a, p23=p24=p25=b, p34=p35=p45=0, p12 free.
#   int_0^inf p12^2 T dp12 = (2/pi)^3 (2ab)^-3 U(a,b),   U(a,b) = sum_l (2l+1) [A_l(a-b) - A_l(a+b)]^3,
#   A_l(q) = int_0^inf cos(q d) f_l(d)^2 dd = pi^2/(4 sinh^2(pi q/2)) [ pi q coth(pi q/2) R_l(q^2) - 2/(2l+1) ],   f_l(d) = Q_l(coth d)/sinh d,
#   R_l(q^2) = int P_l(x)^2 w(x) dx / int w(x) dx over [-1,1], w = ((1+x)/(1-x))^(iq/2).
# The R_l are exact fractions (moments M_k of w: (k+2) M_{k+1} = k M_{k-1} + i q M_k); pi, sinh, coth are 300-bit balls.
# Tail: |A_l(a-b) - A_l(a+b)| <= 2 A_l(0) < 2/(l(2l+1)), so the terms l > L add at most sum 8/(l^3 (2l+1)^2) < 1/(2 L^4).
import sys
from fractions import Fraction as F
from flint import arb, ctx
ctx.prec = 300
L = 40

def legendre(L):
    P = [[F(1)], [F(0), F(1)]]
    for l in range(1, L):
        a = [F(0)] + [F(2*l+1, l+1)*c for c in P[l]]
        for i, c in enumerate(P[l-1]): a[i] -= F(l, l+1)*c
        P.append(a)
    return P
Leg = legendre(L)

def R(q):                      # M_k = i^k n_k with real rational n_k: (k+2) n_{k+1} = q n_k - k n_{k-1}
    n = [F(1)]
    for k in range(2*L+1): n.append((q*n[k] - (k*n[k-1] if k else 0))/(k+2))
    out = []
    for l in range(L+1):
        s = F(0)
        for i, x in enumerate(Leg[l]):
            if x:
                for j, y in enumerate(Leg[l]):
                    if y: s += x*y*n[i+j]*(-1)**((i+j)//2)
        out.append(s)
    return out

def B(x): return arb(x.numerator)/x.denominator

def A(q):
    u = arb.pi()*B(q); sh = (u/2).sinh(); co = (u/2).cosh()/sh
    return [arb.pi()**2/(4*sh*sh)*(u*co*B(p) - arb(2)/(2*l+1)) for l, p in enumerate(R(q))]

ok = True
for a, b, want in ((F(4), F(1), -1), (F(7, 2), F(1), -1), (F(5), F(2), -1), (F(3), F(1), 1), (F(5, 2), F(1, 2), 1)):
    x = A(a-b); y = A(a+b)
    t = [(2*l+1)*(x[l]-y[l])**3 for l in range(L+1)]
    U = sum(t, arb(0)); tail = arb(1)/(2*L**4)
    sign = -1 if U + tail < 0 else (1 if U - tail > 0 else 0); ok &= sign == want
    print('a=%s b=%s' % (a, b), 'terms l=0..4', [v.str(4, radius=False) for v in t[:5]], 'U =', U.str(9), 'tail <', tail.str(3, radius=False),
          {-1: 'NEGATIVE', 1: 'POSITIVE (control)', 0: 'UNDECIDED'}[sign])
    if (a, b) == (4, 1): print('   R_1..R_3 at q=3:', *R(F(3))[1:4], '  (2/pi)^3 U/512 =', ((2/arb.pi())**3*U/512).str(6, radius=False), '(partial sum l <= 40; only its sign is certified)')
print('RESULT collapse by residues:', 'U(4,1) < 0 certified, both controls positive' if ok else 'FAILED')
sys.exit(0 if ok else 1)
