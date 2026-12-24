#!/usr/bin/env python3
"""Program 8. Rigorous enclosures of the critical charge at fixed rho = r_h/r_c for D = 7 to 11, by interval arithmetic (intervals.py).
For every rho two charges X = Q/Q_ext are printed, both exact decimals: at X = low NO scalar-type mode with any l grows (l = 2 to D-4 by
intervals, l >= D-3 by the theorem on harmonics); at X = high a mode with l = 2 grows. In D = 7 there is exactly one critical charge
(Theorem 7), and it lies between them. Floating point (static_mode.py, search.py) only chooses parameters.
usage: critical_charge.py D rho1,rho2,... [M]      exit code 1 if any line is not certified or a control passes"""
import sys,time; import numpy as np
from decimal import Decimal as De, getcontext, ROUND_FLOOR, ROUND_CEILING
from static_mode import theta_end
from search import critical_eps,table
from intervals import unstable,stable,selftest
getcontext().prec=50; W=1e-9
def hole(D,l,rho,X):
    """A and delta = lam_e(A) - lam of the hole with r_h/r_c = rho and Q/Q_ext = X, 50 digits; q_ext from f'(1) = 0"""
    n=D-2; N=n-1; rho,X=De(rho),De(X); sc=rho**N; l0=(1-sc)/(1/rho**2-sc); a=De(N)/(n+1); q=X*X*(a-l0)/(a-l0*sc); lam=l0*(1-q*sc)
    m=(l-1)*(l+n); b=(n+1)*(1-lam+q); A=(b+(b*b+16*m*q).sqrt())/2; qe=A*(A-2)/(2*n*A+4*m); return float(A),float(a*(1-qe)-lam)
def yc_box(D,rho): r=1/float(rho)**(D-3)-1; return np.array([r])
def certify(D,l,rho,X,side,M):
    """the exact hole lies in the box A +- W; growth at delta + W implies growth at delta, no growth at delta - W implies none at delta"""
    A,d=hole(D,l,rho,X); n=D-2; d=d+W if side=='u' else d-W
    if d<=0: return False,9.
    a,dd=np.array([A]),np.array([d]); e=critical_eps(n,l,a,dd,h=.04,passes=10); y=yc_box(D,rho)
    if (e[0]>=0)==(side=='u'): return False,e[0]
    Y,g=table(n,l,a,dd,e,y,y,side,M=M,h=.04); r=unstable(n,l,a-W,a+W,dd,Y,g,y*1.005) if side=='u' else stable(n,l,a-W,a+W,dd,Y,g)
    return bool(r[0][0]),e[0]
def numerical(D,rho):
    lo,hi=.4,.99999
    for _ in range(6):
        X=np.linspace(lo,hi,10); P=[hole(D,2,rho,str(round(x,12))) for x in X]; th=theta_end(D-2,2,[p[0] for p in P],[p[1] for p in P],h=.06)[0]
        j=min(max(int((th<=0).sum())-1,0),8); lo,hi=X[j],X[j+1]
    return float((lo+hi)/2)
if __name__=='__main__':
    t0=time.time(); D=int(sys.argv[1]); rhos=sys.argv[2].split(','); M=int(sys.argv[3]) if len(sys.argv)>3 else 16000; good=selftest(); print('selftest exp, log1p:',good)
    for rho in rhos:
        x=numerical(D,rho); line={}
        for side in 'su':
            for t in (.04,.08,.15,.3,.5):
                v=De(repr(x-t*(1-x) if side=='s' else x+t*(1-x))).quantize(De('1e-5') if x>.99 else De('1e-4'),ROUND_FLOOR if side=='s' else ROUND_CEILING)
                L=range(2,D-3) if side=='s' else (2,)
                if all(certify(D,l,rho,v,side,M)[0] for l in L): line[side]=v; break
        ok=len(line)==2
        # controls: the certificates must refuse a hole on the wrong side
        c=[certify(D,2,rho,De(repr(round(x+.3*(1-x),6))),'s',4000)[0],certify(D,2,rho,De(repr(round(x-.3*(1-x),6))),'u',4000)[0]]; good&=ok and not any(c)
        print(f"D={D} rho={rho}: no growth at Q/Q_ext = {line.get('s','OPEN')}, growth at {line.get('u','OPEN')} (numerical threshold {x:.5f}); controls refused: {not any(c)}",flush=True)
    print(f'seconds {time.time()-t0:.0f}'); print('RESULT ALL CHECKS PASSED' if good else 'RESULT NOT COMPLETE'); sys.exit(0 if good else 1)
