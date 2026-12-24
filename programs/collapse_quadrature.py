# Theorem 1, program 2: the same numbers U(a,b) without residues and without Legendre functions of the second kind.
# D_l = A_l(a-b) - A_l(a+b) = int_0^inf 2 sin(a d) sin(b d) f_l(d)^2 dd by the trapezoid rule in ball arithmetic (step 1/8, nodes up to 24).
# f_l: f_0 = d/sinh d, f_1 = coth d f_0 - 1/sinh d, (l+1) f_{l+1} = (2l+1) coth d f_l - l f_{l-1}.
# Proved error: the integrand is even and analytic for |Im d| < pi/2 with |f_l(x+iy)| <= x/(sinh x cos y), and int over R of (x/sinh x)^2 dx = pi^2/3.
import sys
from fractions import Fraction as F
from flint import arb, ctx
ctx.prec = 900
L = 40; D = 24

def B(x): return arb(x.numerator)/x.denominator

def run(a, b):
    h = arb(1)/8; S = [arb(0)]*(L+1)          # the integrand is 0 at d = 0
    for n in range(1, 8*D+1):
        d = h*n; sh = d.sinh(); co = d.cosh()/sh
        f = [d/sh]; f.append(co*f[0] - 1/sh)
        for l in range(1, L): f.append(((2*l+1)*co*f[l] - l*f[l-1])/(l+1))
        w = 2*h*(B(a)*d).sin()*(B(b)*d).sin()
        for l in range(L+1): S[l] += w*f[l]*f[l]
    y = arb(6)/5
    e1 = 2*arb.pi()**2/3*(B(a+b)*y).exp()/y.cos()**2/((2*arb.pi()*y/h).exp() - 1)     # strip |Im d| < 6/5
    e2 = 16*arb(D)**2*(-2*arb(D)).exp()                                               # nodes beyond D
    e = arb(0, (e1+e2).upper())
    return sum(((2*l+1)*(S[l]+e)**3 for l in range(L+1)), arb(0)), e1+e2

ok = True
for a, b, want in ((F(4), F(1), -1), (F(7, 2), F(1), -1), (F(5), F(2), -1), (F(3), F(1), 1), (F(5, 2), F(1, 2), 1)):
    U, e = run(a, b); tail = arb(1)/(2*L**4)
    sign = -1 if U + tail < 0 else (1 if U - tail > 0 else 0); ok &= sign == want
    print('a=%s b=%s' % (a, b), 'U =', U.str(9), 'tail <', tail.str(3, radius=False), 'quadrature error of each D_l < %.0e' % float(e.upper()),
          {-1: 'NEGATIVE', 1: 'POSITIVE (control)', 0: 'UNDECIDED'}[sign])
print('RESULT collapse by quadrature:', 'U(4,1) < 0 certified, both controls positive' if ok else 'FAILED')
sys.exit(0 if ok else 1)
