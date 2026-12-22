"""Why the random search of version 1.2 missed the O4/D6 solution: the same search (full field content, D6 charge <= 0), with the end point of each start described.
N = ad(e4), A = the brackets into e4, K = the kernel of A.  Floating point.  usage: IT=4000 python3 torus_search_minima.py m4- 60 5"""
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
    fl.append(c); X={names[v]:x[i] for i,v in enumerate(free)}
    f=np.zeros((7,7,7))
    for k,v in X.items():
        if k[:2]=='f_': a_,b_,c_=map(int,k[2:]); f[a_,b_,c_]=v; f[a_,c_,b_]=-v
    o=[1,2,3,5,6]; A_=f[4][np.ix_(o,o)]; w_,V_=np.linalg.svd(A_)[1:]; K_=V_[2:]; N_=np.array([[f[a_,4,b_] for b_ in o] for a_ in o]); W_=V_[:2]
    H_=np.zeros((7,)*3); 
    import itertools as itt
    for k,v in X.items():
        if k[:2]=='H_':
            t_=[int(z) for z in k[2:]]
            for p_ in itt.permutations(range(3)):
                sg=(-1)**sum(p_[a]>p_[b] for a in range(3) for b in range(a+1,3)); H_[t_[p_[0]],t_[p_[1]],t_[p_[2]]]=sg*v
    h_=np.einsum('abc,a,b,c',H_[np.ix_(o,o,o)],*K_); M_=W_@N_@W_.T
    CN=globals().setdefault('CN',[0,0]); nn=np.linalg.norm(N_)
    if c>1e-18 and nn<.3 and w_[2]>1: CN[0]+=1
    elif c>1e-18 and w_[2]<1e-2 and abs(x[tn][-1])<1e-2: CN[1]+=1
    print('start',starts,'sum of squares %.3f'%c,'|N| %.2g'%np.linalg.norm(N_),'svA',np.round(w_,2),'|N K| %.2g'%np.linalg.norm(N_@K_.T),'M',np.round(M_.ravel(),2),'h %.3g'%h_,'t',np.round(x[tn],3),'it',it,flush=True)
    if c<1e-18:
        hits+=1
        S=globals().setdefault("SS",{}); S.setdefault(tuple(np.round(sorted(x[tn]),3)),[0,x.copy()])[0]+=1
        if sol is None: sol=x.copy()
    if c<best[0]: best=(c,x.copy())
print('RESULT starts',starts,'solutions',hits,'| ad(e4) nearly zero and A of rank four:',CN[0],'| A of rank two, D6 charge nearly zero:',CN[1],'| other:',starts-hits-sum(CN))
