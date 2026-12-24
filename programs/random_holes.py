#!/usr/bin/env python3
"""NUMERICAL cross-check of the theorems by the static solver static_mode.py (no deformation, no trial function in it).
Holes are drawn at random in the triangle 0<q<1, 0<lam<N(1-q)/(n+1). unstable <=> theta_end > 0."""
import sys; import numpy as np
from static_mode import theta_end
K=int(sys.argv[1]) if len(sys.argv)>1 else 60; rng=np.random.default_rng(47); good=True
def draw(n,l,K,near=False):
    N=n-1; q=rng.uniform(.02,.98,K); fr=1-10**rng.uniform(-4 if small else -6,-.01,K) if near else rng.uniform(.03,.97,K); lam=N*(1-q)/(n+1)*fr
    m=(l-1)*(l+n); x=1-lam+q; A=((n+1)*x+np.sqrt(((n+1)*x)**2+16*m*q))/2; qe=A*(A-2)/(2*n*A+4*m); d=N*(1-qe)/(n+1)-lam
    return q,lam,m,A,d
small='small' in sys.argv
def run(n,l,K,near=False,h=.22 if small else .08):
    q,lam,m,A,d=draw(n,l,K,near); th,yc,q2,*_=theta_end(n,l,A,d,h=h); assert np.allclose(q,q2,atol=1e-9); return q,lam,m,A,yc,th>0
for n,l in (((4,2),(5,3)) if small else ((3,2),(3,3),(4,2),(4,3),(5,3),(6,4))):
    for near in ((True,) if small else (False,True)):
        *_,u=run(n,l,K,near); print(f'D={n+2} l={l} {"near-extremal" if near else "generic"}: unstable {int(u.sum())} of {K} (theorem: 0)'); good&=not u.any()
for n in (5,7,9):
    q,lam,m,A,yc,u=run(n,2,2*K,True); N=n-1; sc=1/(1+yc); B=n*A/(2*m)
    c1=(n-2)*B*B*sc>n+B*(1+sc); c2=(n+1)*(1-lam)+3*N*q<=2*(n+2)/(n-2)
    print(f'D={n+2} l=2: unstable {int(u.sum())} of {2*K}; closed criterion says unstable for {int(c1.sum())}, wrong {int((c1&~u).sum())}; linear criterion says stable for {int(c2.sum())}, wrong {int((c2&u).sum())}')
    good&=not (c1&~u).any() and not (c2&u).any() and u.any()
print('RESULT ALL CHECKS PASSED' if good else 'RESULT NOT PASSED'); sys.exit(0 if good else 1)
