#!/usr/bin/env python3
"""Program 7. D = 6, l = 2: rigorous lower bound for the thickness of the unstable strip at chosen A (intervals, unstable6 in certify.py).
Upper bound for all A: r_h f'(r_h) < 1e-9 (proof in Section 10, inequalities in check_order.py)."""
import sys; import numpy as np; from static_mode import hole; from intervals import unstable6
good=True
for A,k in ((8.1,1e-16),(8.5,3e-15),(9.0,1e-17)):
    nu=((52*A-222-3*A*A)/(12*(A*A-4*A-6)))**.5*.92; N,m,k2,qe,le,be,_,_=hole(4,2,np.array([A]),np.zeros(1)); om=(4*qe-1)/3; kh=2+3*(be+2)/(1+be)
    r=unstable6([A-1e-6],[A+1e-6],k/kh,[nu],[np.arctan((.25-nu*nu)/nu*1.02)],k/(3*om),[1.],20000)
    bad=unstable6([A-1e-6],[A+1e-6],1e6*k/kh,[nu],[np.arctan((.25-nu*nu)/nu*1.02)],1e6*k/(3*om),[1.],20000)
    print(f"A={A} Q^2/r_h^6={qe[0]:.4f} (extremal value): growing mode for r_h f'(r_h) <= {k:.0e}: {bool(r[0][0])}; control at 1e6 times this value not certified: {not bad[0][0]}"); good&=bool(r[0][0]) and not bad[0][0]
print('RESULT ALL CHECKS PASSED' if good else 'RESULT NOT PASSED'); sys.exit(0 if good else 1)
