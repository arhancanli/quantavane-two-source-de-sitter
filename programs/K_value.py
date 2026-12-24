"""K in floating point, from the published formula and from the identity, against the proved lower bound. No error bounds.
Argument one: only the hole (19/20, 1, 2) with m = 0 and l = 0, 1."""
import sys, math
from radial import *
from constants_plain import lower_bound
print = __import__('functools').partial(print, flush=True)
bad = False; ALL = ((.95, 2., 0., 3), (.95, 2., .0025, 3), (.98, 2., 0., 2), (.98, 1.1, 0., 2))
for a, c, m, L in (((.95, 2., 0., 1),) if sys.argv[1:] == ['one'] else ALL):
    b = Hole(a, 1., c); s = []
    for l in range(L+1):
        v = u = g0 = 0
        for w, gw in nodes(b, 6, 10):
            S = scattering(b, w, l, m); v += gw*w*direct(b, w, S); u += gw*w*identity(b, w, l, m, S)
            g0 += gw*w*abs(S[0])**2*(coth(math.pi*w/b.kc)-coth(math.pi*w/b.kp))
        s.append((v, u, g0))
    f = 1/(16*math.pi**2*a*a); K1 = f*sum((2*l+1)*x[0] for l, x in enumerate(s)); K2 = f*sum((2*l+1)*x[1] for l, x in enumerate(s))
    lo = lower_bound(a, c, m); ok = K2 >= lo > 0 and abs(K1/K2-1) < 1e-5; bad |= not ok
    print('hole', a, 1, c, 'm', m, 'K direct %.5e identity %.5e proved lower bound %.5e' % (K1, K2, lo), 'ok' if ok else 'FAIL')
    print('   I_l (identity)', ['%.3e' % x[1] for x in s], ' int w tau_l (c_c-c_+)', ['%.3e' % x[2] for x in s], ' k_-^2/12 %.3e' % (b.km**2/12))
print('RESULT K_value:', 'FAIL' if bad else 'numerical K is above the proved lower bound at every hole')
sys.exit(bad)
