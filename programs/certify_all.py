#!/usr/bin/env python3
"""Certified enclosure of the instability threshold, D = n+2 >= 7. usage: certify_all.py n l J M [small]
The A-range from A_N + 0.02 R to A_N + top*R (A_N = 2m/(n-2), below it U >= 0; R = 2(l+n) - A_N) is cut into J adjacent boxes.
For every box: UNSTABLE for delta <= du and STABLE for delta >= ds (this l), delta = lam_e(A) - lam, both by intervals (certify.py).
'small': eight boxes of the same width, for a test only. Floating point is used to choose parameters, never to decide."""
import sys,time; import numpy as np
from static import threshold,yc_of,hole,coords
from search import best_u,best_s
from certify import unstable,stable,selftest
t0=time.time(); n,l,J,M=map(int,sys.argv[1:5]); small='small' in sys.argv; top={5:.80,6:.90}.get(n,.94)
m=(l-1)*(l+n); AN=2*m/(n-2); R=2*(l+n)-AN; E=AN+R*np.linspace(.02,top,J+1); lo,hi=E[:-1],E[1:]
if small: k=np.linspace(0,J-1,8).astype(int); lo,hi=lo[k],hi[k]
J=len(lo); c=(lo+hi)/2; g=AN+R*np.linspace(.02,top,10 if small else 48)
t,le,qe,be=threshold(n,l,g,1e-3,.97,passes=2 if small else 4,k=8,h=.15 if small else .06)
has=t>0; lt=np.interp(c,g[has],np.log(t[has])) if has.any() else np.full(J,np.log(1e-3))
N,mm,k2,qe,le,be,_,_=hole(n,l,c,0*c); ds=np.exp(lt)*le; none=not has.any()
du=np.zeros(J); dsup=np.full(J,np.inf); rng=np.random.default_rng(47); step=8 if small else 40
def blocks(ix): return [ix[i:i+step] for i in range(0,len(ix),step)]
print('selftest of exp, log1p:',selftest())
for fac in (() if none else ((.75,.45) if small else (.9,.8,.7,.6,.45,.3,.15,.05))):
    for ix in blocks(np.where(du==0)[0]):
        if len(ix)==0: continue
        d=ds[ix]*fac; b,a=best_u(n,l,c[ix],d,np.array([.2,.3,.4,.5,.6,.8,1.1]),np.exp(np.linspace(np.log(.004),np.log(2),10)))
        yc=yc_of(n,qe[ix],be[ix],d); ok,_,_=unstable(n,l,lo[ix],hi[ix],d,a[:,0],a[:,1],yc*.985,yc*1.015,M); du[ix[ok]]=d[ok]
for fac in ((2.,) if small else (1.2,1.35,1.5,1.75,2,2.5,3.5,5,8,12)):
    for ix in blocks(np.where(np.isinf(dsup))[0]):
        if len(ix)==0: continue
        d=np.minimum(ds[ix]*fac,.98*le[ix]); b,a=best_s(n,l,c[ix],d,1200 if small else 6000,rng)
        yc=yc_of(n,qe[ix],be[ix],d); ok,_=stable(n,l,lo[ix],hi[ix],d,a[:,0],a[:,1],a[:,2],a[:,3],yc*1.01,M); dsup[ix[ok]]=d[ok]
print(f'D={n+2} l={l} boxes={J} width={hi[0]-lo[0]:.4f} cells={M} seconds={time.time()-t0:.1f}')
print('unstable side certified in',int((du>0).sum()),'boxes, stable side in',int(np.isfinite(dsup).sum()))
print('columns: A, q_e | d*(numerical), du/d*, ds/d* | r_h/r_c and Q/Q_ext of the certified unstable and of the certified stable hole at the box centre')
for j in range(0,J,1 if small else max(1,J//24)):
    s=f'{c[j]:8.4f} {qe[j]:.4f} | {ds[j]:.3e} {du[j]/ds[j]:.2f} {dsup[j]/ds[j]:.2f} |'
    for d in (du[j],dsup[j]):
        if d>0 and np.isfinite(d): r=coords(n,c[j:j+1],np.array([d]),le[j:j+1],qe[j:j+1],be[j:j+1]); s+=f' {r[0][0]:.4f} {r[1][0]:.4f}'
        else: s+='   -      -   '
    print(s)
full=(none or (du>0).all()) and np.isfinite(dsup).all()
print('RESULT',f'D={n+2} l={l}','ALL BOXES CERTIFIED' if full else 'SOME BOXES OPEN (listed with 0.00 or inf)')
bad=[f'{c[j]:.3f}{"u" if du[j]==0 and not none else ""}{"s" if np.isinf(dsup[j]) else ""}' for j in range(J) if (du[j]==0 and not none) or np.isinf(dsup[j])]
print('open boxes:',len(bad),' '.join(bad[:40]))
