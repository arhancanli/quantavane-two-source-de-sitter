# NUMERICAL, second program (component bookkeeping of ../n8loop2/torus_solve.py generalised): all fermion shifts invariant under a torus with gravitino weights +-w_m (8 different weights),
# solved from random starts with all quadratic constraints and flat-vacuum equations; nothing is assumed about neutral vectors.   usage: relation_solve.py R4|R1|FREE SEED SECONDS
import numpy as np, itertools, sys, time
from collections import defaultdict
t0=time.time(); kind=sys.argv[1]; rng=np.random.default_rng(int(sys.argv[2])); T=float(sys.argv[3])
w={'R4':[(1,0,0,0),(1,1,0,0),(1,-1,0,0),(0,0,1,0)],'R1':[(1,0,0,0),(0,1,0,0),(0,0,1,0),(-1,-1,-1,0)],'FREE':[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]}[kind]
R8=range(8); we=[tuple((1 if i%2==0 else -1)*x for x in w[i//2]) for i in R8]; wt=lambda *P: tuple(sum(we[i][c] for i in P) for c in range(4)); zero=(0,)*4
sgn=lambda p:(-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p))); perms3=[(p,sgn(p)) for p in itertools.permutations(range(3))]
slots=[(i,t) for i in R8 for t in itertools.combinations(R8,3) if wt(*t)==we[i]]; ns=len(slots); nz={}
extra=[a for a,(i,t) in enumerate(slots) if not (i in t)]
for a,(i,t) in enumerate(slots):
    for p,s in perms3: nz[(i,)+tuple(t[k] for k in p)]=(a,s)
nv=2*ns+4; A1=lambda i,j: 2*ns+i//2 if i//2==j//2 and i!=j else None; eq=defaultdict(lambda: defaultdict(float))
def add(k,a,b,c): eq[k][min(a,b),max(a,b)]+=c
by=defaultdict(list)
for (i,k,a,b),(s,g) in nz.items(): by[a,b].append((i,k,s,g))
E=defaultdict(list)
for L in by.values():
    for i,k,s,g in L:
        for l,j,s2,g2 in L: E[i,k,l,j].append((s,ns+s2,g*g2))
def addE(k,key,c):
    for a,b,g in E.get(key,()): add(k,a,b,c*g)
def B(k,i,j,c):
    for m in R8: addE(k,(i,m,j,m),c)
def C(k,i,j,c):
    for m in R8: addE(k,(m,j,m,i),c)
def HH(k,c):
    for m in range(4): add(k,2*ns+m,2*ns+m,2*c)
for i in R8: B(('A7',i),i,i,1); add(('A7',i),2*ns+i//2,2*ns+i//2,-18); C(('A8',i),i,i,1); HH(('A8',i),-2); add(('A8',i),2*ns+i//2,2*ns+i//2,-2)
for k,m,l,n in itertools.product(R8,repeat=4):
    if wt(k,m)!=wt(l,n): continue
    K=('A1',k,m,l,n); addE(K,(n,m,k,l),1); addE(K,(l,k,m,n),-1)
    for x,y in ((k,m),(m,k)):
        i=y^1
        if (x,l,n,i) in nz: s,g=nz[x,l,n,i]; add(K,ns+s,A1(y,i),-2*g)
    for x,y in ((n,l),(l,n)):
        i=y^1
        if (x,m,k,i) in nz: s,g=nz[x,m,k,i]; add(K,s,A1(y,i),-2*g)
    if l==m and n==k: add(K,2*ns+n//2,2*ns+n//2,-2); add(K,2*ns+l//2,2*ns+l//2,2)
trip=list(itertools.combinations(R8,3))
def Wadd(k,i,j,x,y,c): addE(k,(i,x,y,j),-c); addE(k,(j,x,y,i),c); addE(k,(i,y,x,j),c); addE(k,(j,y,x,i),-c)
for P in trip:
    for Q in trip:
        if wt(*P)!=wt(*Q): continue
        K=('A4',P,Q)
        for r in R8:
            if (r,)+P in nz and (r,)+Q in nz: s,g=nz[(r,)+P]; s2,g2=nz[(r,)+Q]; add(K,ns+s,s2,g*g2)
        for c in range(3):
            for d in range(3):
                e=(-1)**(c+d); pc=[P[x] for x in range(3) if x!=c]; qd=[Q[x] for x in range(3) if x!=d]
                for r in R8:
                    u=(Q[d],r,pc[0],pc[1]); v=(P[c],qd[0],qd[1],r)
                    if u in nz and v in nz: add(K,ns+nz[u][0],nz[v][0],-e*nz[u][1]*nz[v][1])
                if P[c]==Q[d]: Wadd(K,pc[0],pc[1],qd[0],qd[1],e/4)
                if pc==qd: C(K,P[c],Q[d],-e/2)
        if P==Q:
            for i in R8: B(K,i,i,1/6)
P4=[(p,sgn(p)) for p in itertools.permutations(range(4))]
for F in itertools.combinations(R8,4):
    if wt(*F)!=zero: continue
    G=[i for i in R8 if i not in F]; e0=sgn(F+tuple(G))
    for pm,s in P4:
        a,b,c,d=[G[i] for i in pm]; m,n,r,j=[F[i] for i in pm]
        for k in R8:
            for e in R8:
                u,v=(e,k,a,b),(k,c,d,e)
                if u in nz and v in nz: add(('A11',F),nz[u][0],nz[v][0],.75*e0*s*nz[u][1]*nz[v][1])
                u,v=(e,k,m,n),(k,r,j,e)
                if u in nz and v in nz: add(('A12',F),ns+nz[u][0],ns+nz[v][0],18*s/24*nz[u][1]*nz[v][1])
        if (j^1,m,n,r) in nz: add(('A11',F),ns+nz[j^1,m,n,r][0],A1(j,j^1),s*nz[j^1,m,n,r][1])
        if (d^1,a,b,c) in nz: add(('A12',F),nz[d^1,a,b,c][0],A1(d,d^1),e0*s*nz[d^1,a,b,c][1])
keys=[k for k in eq if any(abs(c)>1e-12 for c in eq[k].values())]; Q=np.zeros((len(keys),nv,nv))
for r,k in enumerate(keys):
    for (a,b),c in eq[k].items(): Q[r,a,b]+=c/2; Q[r,b,a]+=c/2
I=np.eye(ns); Pm=np.zeros((nv,nv),complex); Pm[:ns,:ns]=I; Pm[:ns,ns:2*ns]=1j*I; Pm[ns:2*ns,:ns]=I; Pm[ns:2*ns,ns:2*ns]=-1j*I; Pm[2*ns:,2*ns:]=np.eye(4)
tr=defaultdict(lambda: np.zeros(nv))
for (i,j,k,l),(a,s) in nz.items():
    if i==j and k<l: tr[k,l][a]+=s
Tr=np.array(list(tr.values())); q,rr=np.linalg.qr(Q.reshape(len(keys),-1).T); ke=np.abs(np.diag(rr))>1e-9; Q=Q if len(keys)<400 else Q
print(kind,'components',ns,'extra',[(slots[a][0],slots[a][1]) for a in extra],'equations',len(keys),'set-up %.2f s'%(time.time()-t0))
def RJ(x):
    y=Pm@x; Qy=Q@y; r=Qy@y; J=2*Qy@Pm; r=np.concatenate([r,3*Tr@y]); J=np.concatenate([J,3*Tr@Pm]); r=np.concatenate([r.real,r.imag,[3*((x[2*ns:]**2).sum()-1)]])
    j=np.zeros(nv); j[2*ns:]=6*x[2*ns:]; return r,np.concatenate([J.real,J.imag,[j]])
n=0; done=[]
while time.time()-t0<T:
    n+=1; x=np.concatenate([rng.normal(size=2*ns)*rng.choice([.2,.4,.7]),rng.uniform(.2,.8,4)]); lam=1e-1; r,J=RJ(x); f=r@r
    for it in range(150):
        try: d=np.linalg.solve(J.T@J+lam*np.eye(nv),-J.T@r)
        except np.linalg.LinAlgError:  # flat directions and lam near rounding: more damping
            lam=max(lam*100,1e-12); continue
        r2,J2=RJ(x+d); f2=r2@r2
        if f2<f: x,r,J,f=x+d,r2,J2,f2; lam=max(lam*.2,1e-14)
        else: lam=min(lam*6,1e6)
        if f<1e-24 or lam>1e5 or time.time()-t0>T+.2: break
    z=x[:ns]+1j*x[ns:2*ns]; al=np.zeros((8,4),complex)
    for a,(i,t) in enumerate(slots):
        if i in t: rest=[c for c in t if c!=i]; al[i,rest[0]//2]=z[a]*sgn(tuple([i]+rest))
    done.append((f,np.linalg.norm(z[extra]) if extra else 0.,np.linalg.norm(al[0::2]+al[1::2]),np.abs(x[2*ns:]),np.abs(z[extra])))
ok=[d for d in done if d[0]<1e-18]; print('starts',n,'solved',len(ok),'all mu>1e-3:',sum(d[3].min()>1e-3 for d in ok)); good=[d for d in ok if d[3].min()>1e-3]
if good: print('largest |extra| %.2e'%max(d[1] for d in good),'largest |sigma| %.2e'%max(d[2] for d in good))
for d in sorted(good,key=lambda d:-d[1])[:3]: print('  |extra| %.4f |sigma| %.1e mu'%(d[1],d[2]),d[3].round(4),'components',d[4].round(4))
print('%.2f s'%(time.time()-t0))
