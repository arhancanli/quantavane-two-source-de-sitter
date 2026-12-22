"""Random search for O4-planes with D6-branes inside the class left by the Proposition on this pair: the kernel K of A has dimension three and is central.
Indices 0,1 = complement of K; 2,3,4 = K; the fifth direction E carries the O4-planes.  Lam=1, D6 charge -T with T=(|n1|^2+|n2|^2)/2 (negative by construction).
Levenberg-Marquardt, floating point.  usage: torus_search_restricted.py seconds seed"""
import sys,time,numpy as np
from itertools import combinations
NV=1+3+6+10+10+10+10
def unpack(x):
    al=x[0]; N=np.zeros((5,5)); N[0,0]=x[1];N[1,1]=-x[1];N[0,1]=x[2];N[1,0]=x[3]; N[2:,0]=x[4:7];N[2:,1]=x[7:10]
    def tri(v):
        H=np.zeros((5,5,5))
        for q,(i,j,k) in enumerate(combinations(range(5),3)):
            for (a,b,c),s in (((i,j,k),1),((j,k,i),1),((k,i,j),1),((j,i,k),-1),((i,k,j),-1),((k,j,i),-1)): H[a,b,c]=s*v[q]
        return H
    H=tri(x[10:20]); Om=tri(x[20:30]); F=np.zeros((5,5))
    for q,(i,j) in enumerate(combinations(range(5),2)): F[i,j]=x[30+q];F[j,i]=-x[30+q]
    return al,N,H,Om,F,x[40:45],x[45:50]
eps=np.zeros((5,)*5)
from itertools import permutations
for p in permutations(range(5)):
    s=1
    for i in range(5):
        for j in range(i): s*=1 if p[i]>p[j] else -1
    eps[p]=s
EPS3=eps.reshape(125,25)
def groups(x,one=1.):
    al,N,H,Om,F,n1,n2=unpack(x); L=one*one; A=np.zeros((5,5)); A[0,1]=al;A[1,0]=-al
    T=.5*(n1@n1+n2@n2); H2=(H*H).sum()/6; O2=(Om*Om).sum()/6; F2=(F*F).sum()/2
    G=np.einsum('abcde,de->abc',eps,F)/2
    HG=(H*G).sum()/6; t4=al*Om[2,3,4]+HG
    g={}
    g['s1']=[t4-T-F2-O2-4*L]; g['s2']=[t4-3*T+2*H2-3*F2-O2]
    S=(N+N.T)/2; g['EE']=[.5*al*al-(S*S).sum()-L-.5*O2-.5*T]
    AN=A@N; Ric=.5*(AN+AN.T)-.5*N.T@N-.5*A@A.T+.5*N@N.T
    R=.5*np.einsum('abc,dbc->ad',H,H)/2+.5*np.einsum('abc,dbc->ad',Om,Om)/2+.5*F@F.T-.5*(T*np.eye(5)-np.outer(n1,n1)-np.outer(n2,n2))-.25*(t4-T+F2+O2)*np.eye(5)
    E=Ric-R
    g['EK']=[E[i,j] for i in range(2,5) for j in range(i,5)]; g['EX']=list(E[:2,2:].ravel()); g['EW']=[E[0,0],E[1,1],E[0,1]]
    dH=np.einsum('xa,xbc->abc',N,H); dH=dH+dH.transpose(1,2,0)+dH.transpose(2,0,1); g['dH']=[dH[t] for t in combinations(range(5),3)]
    dO=np.einsum('ax,xbc->abc',N,Om); dO=dO+dO.transpose(1,2,0)+dO.transpose(2,0,1); g['F4']=[dO[t] for t in combinations(range(5),3)]
    g['F2']=[al*F[0,1]-(H*Om).sum()/6]
    he=[]
    for b in range(5):
        bF=np.zeros((5,5,5)); bF[b]=F; bF=bF+bF.transpose(1,2,0)+bF.transpose(2,0,1); 
        he.append((al*H[0,1,b] if b>1 else 0)-(bF*Om).sum()/6)
    g['Hk']=he[2:]; g['Hw']=he[:2]
    dF=N.T@F+F@N-np.outer(n1,n2)+np.outer(n2,n1); g['BI2']=[dF[t] for t in combinations(range(5),2)]
    g['nn']=[n1@n2,n1@n1-n2@n2]
    return g
if __name__=='__main__':
    T0,seed=float(sys.argv[1]),int(sys.argv[2]); rng=np.random.default_rng(seed)
    use=list(groups(np.zeros(NV)).keys())
    f=lambda x: np.concatenate([np.atleast_1d(groups(x[:NV],x[NV])[k]) for k in use])
    n1=NV+1; e=np.eye(n1); d=[f(e[i]) for i in range(n1)]; m=len(d[0]); Q=np.zeros((n1,n1,m))
    for i in range(n1):
        Q[i,i]=d[i]
        for j in range(i): Q[i,j]=Q[j,i]=(f(e[i]+e[j])-d[i]-d[j])/2
    fr=list(range(NV)); Q2=Q.reshape(n1,-1); nf=len(fr)
    best=(9e9,None); hits=0; st=0; t0=time.time(); fl=[]; sols=[]
    while time.time()-t0<T0:
        x=np.zeros(n1); x[fr]=rng.normal(size=nf)*np.exp(rng.uniform(-.5,1.5)); x[NV]=1; mu=1.; J=2*(x@Q2).reshape(n1,m); r=x@J/2; c=r@r; st+=1
        for it in range(400):
            Jf=J[fr]; Hh=Jf@Jf.T; G=Jf@r
            for _ in range(12):
                y=x.copy(); y[fr]-=np.linalg.solve(Hh+mu*np.eye(nf),G); Jy=2*(y@Q2).reshape(n1,m); ry=y@Jy/2; cy=ry@ry
                if cy<c: break
                mu*=4
            else: break
            dc=c-cy; x,J,r,c=y,Jy,ry,cy; mu=max(mu/5,1e-12)
            if c<1e-22 or (it>60 and dc<1e-6*c and mu<1e6) or np.abs(x).max()>1e5: break
        fl.append(c)
        if c<1e-17: hits+=1; sols.append(x.copy())
        if c<best[0]: best=(c,x.copy())
    sv=[]
    for x in sols[:20]:
        J=2*(x@Q2).reshape(n1,m)[fr]; sv.append(int((np.linalg.svd(J,compute_uv=False)<1e-6*np.linalg.norm(J)).sum()))
    print('dimension of the null space of the linearised equations at the solutions (5 of it are rotations of the frame and of the pair n1, n2):',sorted(set(sv)))
    print('RESULT starts',st,'converge',hits,'fraction %.2f'%(hits/st))
