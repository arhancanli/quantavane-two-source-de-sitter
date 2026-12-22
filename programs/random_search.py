"""Random-start Levenberg-Marquardt search at Lam=1 (floating point).  usage: random_search.py class seconds [seed]
class: a key of CL in classes.py; a trailing - forces t<=0 for every set after the first.  Environment IT = iterations per start (400)."""
import sys,time,numpy as np
from classes import *
cl0,T=sys.argv[1],float(sys.argv[2]); cl=cl0.rstrip('-'); rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 1)
ctx,names,g,P=system(*CL[cl]); names=[str(x) for x in names]; nv=len(names); L=names.index('Lam'); one=nv
E,I,J,C=[],[],[],[]; m=0
for k,p in P.items():
    for e,c in p.terms():
        idx=[i for i,x in enumerate(e) for _ in range(int(x))]; c=float(c.p)/float(c.q) if hasattr(c,'p') else float(c)
        idx=[one if i==L else i for i in idx]
        if cl0.endswith('-') and len(idx)==1 and idx[0]<nv and names[idx[0]][0]=='t' and names[idx[0]]!='t0': idx=idx*2; c=-c
        while len(idx)<2: idx.append(one)
        E.append(m);I.append(idx[0]);J.append(idx[1]);C.append(c)
    m+=1
E,I,J=map(np.array,(E,I,J)); C=np.array(C)
free=[i for i in range(nv) if i!=L]; pos={v:i for i,v in enumerate(free)}
FI=np.array([pos.get(i,len(free)) for i in I]); FJ=np.array([pos.get(i,len(free)) for i in J]); nf=len(free)
def res(x): return np.bincount(E,C*x[FI]*x[FJ],m)
def jac(x):
    A=np.bincount(E*(nf+1)+FI,C*x[FJ],m*(nf+1))+np.bincount(E*(nf+1)+FJ,C*x[FI],m*(nf+1)); return A.reshape(m,nf+1)[:,:nf]
tn=[i for i,v in enumerate(free) if names[v][0]=='t']
t0=time.time(); best=(1e9,None); hits=0; starts=0; fl=[]; sol=None
while time.time()-t0<T:
    x=np.append(rng.normal(size=nf)*np.exp(rng.uniform(-.5,1.5)),1.); mu=1.; r=res(x); c=r@r; starts+=1
    for it in range(int(__import__("os").environ.get("IT","400"))):
        A=jac(x); G=A.T@r; Hh=A.T@A; 
        for _ in range(12):
            dx=np.linalg.solve(Hh+mu*np.eye(nf),-G); y=x.copy(); y[:nf]+=dx; ry=res(y); cy=ry@ry
            if cy<c: break
            mu*=4
        else: break
        dc=c-cy; x,r,c=y,ry,cy; mu=max(mu/5,1e-12)
        if c<1e-22 or (it>60 and dc<1e-7*c and mu<1e6): break
        if np.abs(x).max()>1e5: break
    fl.append(c)
    if c<1e-18:
        hits+=1
        S=globals().setdefault("SS",{}); S.setdefault(tuple(np.round(sorted(x[tn]),3)),[0,x.copy()])[0]+=1
        if sol is None: sol=x.copy()
    if c<best[0]: best=(c,x.copy())
fl=np.array(fl); q=np.quantile(fl,[0,.1,.5])
print(cl0,'vars',nf,'eqs',m,'starts',starts,'HITS',hits,'min10%%50%% %.3g %.3g %.3g'%tuple(q),'max|x| at best %.3g'%np.abs(best[1]).max(),'t at best',np.round(best[1][tn],3))
if hits: print('  t of a solution',np.round(sol[tn],3))
for k,(n_,xx) in sorted(globals().get('SS',{}).items(),key=lambda z:-z[1][0])[:8]: print('   distinct t',k,'count',n_,'|x| %.4f'%np.linalg.norm(xx[:nf]))
print('   number of distinct t-vectors',len(globals().get('SS',{})))
