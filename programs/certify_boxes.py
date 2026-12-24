#!/usr/bin/env python3
"""Interval certificate of the threshold of Theorem 5 on a whole range of A. usage: certify_boxes.py n l J M [first last] [small]
The range A_N + 0.02 R <= A <= A_N + top R (A_N = 2m/(n-2), below it U >= 0 and nothing grows; R = 2(l+n) - A_N) is cut into J adjacent
boxes; a box that is not certified is halved, up to 6 times. For every box, with delta = lam_e(A) - lam:
  side u: growth for 0 <= delta <= du (du = 0.8 times the numerical threshold);  side s: no growth with this l for delta >= ds (1.25 times).
M is the number of cells in r for side s; side u uses 2M; on side s cells that fail are cut finer.
M = 12000 is enough for D = 7
All pairs go to boxes_n_l.csv. The program prints exactly which A-ranges are certified and ends with exit code 1 if any box is open.
Harmonics l >= 3: the numerical threshold can be too small to be seen. Whether the extremal end of the segment grows by the near-horizon
bound is decided exactly (sign of a quadratic in A); such boxes are listed as 'end grows, thickness not certified', never as 'no growth'."""
import sys,time; import numpy as np
from fractions import Fraction as Q
from static_mode import threshold,yc_of,hole
from search import critical_eps,table
from intervals import unstable,stable,selftest
t0=time.time(); n,l,J,M=map(int,sys.argv[1:5]); small='small' in sys.argv; top={5:.80,6:.90}.get(n,.94); FLOOR=1e-3
m=(l-1)*(l+n); k2=l*(l+n-1); N=n-1; AN=2*m/(n-2); R=2*(l+n)-AN; E=AN+R*np.linspace(.02,top,J+1); B=list(zip(E[:-1],E[1:],[0]*J))
rest=[a for a in sys.argv[5:] if a!='small']; B=B[int(rest[0]):int(rest[1])] if rest else B
if small: B=[(E[i]+(E[i+1]-E[i])*.5,E[i]+(E[i+1]-E[i])*.6,0) for i in np.linspace(0,J-1,3).astype(int)]
def T(A): A=Q(A); return N*n*A*A-(4*n*N+8*k2*(n-2))*A+16*k2*m-4*N*m              # < 0: the extremal end grows (near-horizon bound)
vertex=Q(4*n*N+8*k2*(n-2),2*N*n); disc=T(vertex)
def end_grows(a,b): return T(a)<0 and T(b)<0                                     # T is convex: negative at both ends means negative between
def thr(c):
    t=np.zeros(len(c)); 
    for i in range(0,len(c),60): t[i:i+60]=threshold(n,l,c[i:i+60],FLOOR,.97,passes=3 if small else 5,k=8,h=.12 if small else .06)[0]
    return t
def run(lo,hi,d,side,depth=0):
    c=(lo+hi)/2; b=[yc_of(n,hole(n,l,X,0*X)[3],hole(n,l,X,0*X)[5],d) for X in (lo,c,hi)]; e=critical_eps(n,l,c,d,passes=10,h=.05); yl,yh=np.min(b,0),np.max(b,0)
    good=(e<0) if side=='u' else (e>0); r=np.zeros(len(c),bool); k=np.where(good)[0]
    if len(k):
        Y,g=table(n,l,c[k],d[k],e[k],yl[k],yh[k],side,M=2*M if side=='u' else M,h=.05); q=unstable(n,l,lo[k],hi[k],d[k],Y,g,yh[k]*1.005) if side=='u' else stable(n,l,lo[k],hi[k],d[k],Y,g); r[k]=q[0]
    return r
ok=selftest(); print('selftest exp, log1p:',ok); rows=[]; openb={'u':[],'s':[]}; note=[]; todo={'u':B,'s':B}
for side in 'us':
    work=todo[side]
    while work:
        nxt=[]
        for i in range(0,len(work),24):
            w=work[i:i+24]; lo,hi=np.array([x[0] for x in w]),np.array([x[1] for x in w]); c=(lo+hi)/2; le=hole(n,l,c,0*c)[4]; t=thr(c)
            d=t*le*.8 if side=='u' else np.maximum(1.25*t,2*FLOOR)*le; have=(t>0) if side=='u' else np.ones(len(c),bool); r=np.zeros(len(c),bool); k=np.where(have)[0]
            if len(k): r[k]=run(lo[k],hi[k],d[k],side,w[0][2])
            for j,x in enumerate(w):
                if r[j]: rows.append((side,lo[j],hi[j],d[j]))
                elif side=='u' and not have[j]: note.append((lo[j],hi[j],end_grows(lo[j],hi[j])))
                elif x[2]<6: mid=(lo[j]+hi[j])/2; nxt+=[(lo[j],mid,x[2]+1),(mid,hi[j],x[2]+1)]
                else: openb[side].append((lo[j],hi[j]))
        work=nxt
with open(f'boxes_{n}_{l}.csv','w') as F:
    F.write('side,A_low,A_high,delta\n'); [F.write(f'{a},{b!r},{c!r},{d!r}\n'.replace('np.float64(','').replace(')','')) for a,b,c,d in sorted(rows)]
def ranges(z):
    out=[]
    for a,b in sorted(z):
        if out and abs(out[-1][1]-a)<1e-12: out[-1][1]=b
        else: out.append([a,b])
    return ', '.join(f'[{a:.4f}, {b:.4f}]' for a,b in out) or 'none'
print(f'D={n+2} l={l}: requested A-range {ranges([(b[0],b[1]) for b in B])}')
print('  growth side certified for A in',ranges([(r[1],r[2]) for r in rows if r[0]=='u'])); print('  no-growth side certified for A in',ranges([(r[1],r[2]) for r in rows if r[0]=='s']))
print('  open, growth side:',ranges(openb['u']),'; open, no-growth side:',ranges(openb['s']))
if note: print('  no numerical threshold above',FLOOR,'lam_e for A in',ranges([x[:2] for x in note]),'; of these the extremal end grows (exact) for A in',ranges([x[:2] for x in note if x[2]]))
c=np.array([(x[0]+x[1])/2 for x in B[::max(1,len(B)//3)]]); t=thr(c); c,t=c[t>0],t[t>0]; bad=False
if len(c): le=hole(n,l,c,0*c)[4]; z=1e-6; bad=run(c-z,c+z,1.3*t*le,'u').any() or run(c-z,c+z,.7*t*le,'s').any(); print('  controls (growth at 1.3, no growth at 0.7 of the threshold) refused:',not bad)
full=ok and not openb['u'] and not openb['s'] and not note and not bad
print(f'  boxes {len(rows)}, cells {M}, seconds {time.time()-t0:.0f}'); print('RESULT ALL CHECKS PASSED' if full else 'RESULT NOT COMPLETE'); sys.exit(0 if full else 1)
