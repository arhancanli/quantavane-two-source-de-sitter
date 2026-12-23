import numpy as np, itertools as it
E=3
TR=(0,1,2,4,5)
def full(d,k):
    A=np.zeros((6,)*k)
    for t,v in d.items():
        for p in it.permutations(range(k)):
            s=1
            for i in range(k):
                for j in range(i): s*=1 if p[j]<p[i] else -1
            A[tuple(t[i] for i in p)]=s*v
    return A
def farr(f):
    A=np.zeros((6,6,6))
    for k,v in f.items(): A[k]=v
    return A
# 33 fields: list of (d,h,B,C1,C3), kinetic norm 2d^2+tr h^2+B^2/2+C^2/2
def basis():
    L=[]; z=lambda:[0.0,np.zeros((6,6)),np.zeros((6,6)),np.zeros(6),np.zeros((6,6,6))]
    def put(name,fn,kin): x=z(); fn(x); L.append((name,x,kin))
    def fd(x): x[0]=1.0
    put('d',fd,2)
    for i in range(6): put('h%d%d'%(i+1,i+1),lambda x:x[1].__setitem__((i,i),1.0),1)
    for i,j in it.combinations(TR,2):
        def fh(x): x[1][i,j]=x[1][j,i]=1.0
        put('h%d%d'%(i+1,j+1),fh,2)
    for i in TR:
        def fb(x): x[2][E,i]=1.0; x[2][i,E]=-1.0
        put('B4%d'%(i+1),fb,.5)
    put('C4',lambda x:x[3].__setitem__(E,1.0),.5)
    for t in it.combinations(TR,3):
        def fc(x): x[4][:]=full({t:1.0},3)
        put('C%d%d%d'%tuple(i+1 for i in t),fc,.5)
    return L
BAS=basis(); NAMES=[b[0] for b in BAS]; KIN=np.array([b[2] for b in BAS],float)
STK=[np.array([b[1][m] for b in BAS]) for m in range(5)]
def comb(W): return [np.tensordot(W,S,1) for S in STK]     # W: K x 33
def asw(w,h,k):  # - sum over slots h.w
    L='abcd'[:k]; o=0
    for s in range(k): o=o-np.einsum('kz%s,k%s->k%s'%(L[s],L.replace(L[s],'z'),L),h,w,L and w*0 if False else w) if False else o-np.einsum('kz%s,k%s->k%s'%(L[s],L.replace(L[s],'z'),L),h,w)
    return o
def af(f,h): return np.einsum('kax,kxbc->kabc',h,f)-np.einsum('kxb,kaxc->kabc',h,f)-np.einsum('kxc,kabx->kabc',h,f)
def series(w0,w1,w2,h,A):
    a=A(w0); b=A(a); return w0,w1+a,w2+A(w1)+b/2
def nr(s,c):
    x=lambda a,b:(a*b).reshape(len(a),-1).sum(1)*c
    return np.array([x(s[0],s[0]),2*x(s[0],s[1]),2*x(s[0],s[2])+x(s[1],s[1])])
def quad(P,W):
    """V,V',V'' for the K directions W (K x 33)"""
    f,H,F2,F4,t4,T,j=P; K=len(W); d,h,B,C1,C3=comb(W); up=lambda A:np.broadcast_to(A,(K,)+A.shape)
    g2=-np.einsum('ke,eab->kab',C1,f)
    t=np.einsum('eab,kec->kabc',f,B); H1=-(t+t.transpose(0,3,1,2)+t.transpose(0,2,3,1))
    c=np.einsum('eab,kecd->kabcd',f,C3)   # C([a,b],c,d)
    g4=-(c-c.transpose(0,1,3,2,4)+c.transpose(0,1,3,4,2)+c.transpose(0,3,1,2,4)-c.transpose(0,3,1,4,2)+c.transpose(0,3,4,1,2))
    hc=np.einsum('abc,kd->kabcd',H,C1)
    g4=g4-(hc-hc.transpose(0,1,2,4,3)+hc.transpose(0,1,4,2,3)-hc.transpose(0,4,1,2,3))
    def w22(x,y):
        q=np.einsum('kab,kcd->kabcd',x,y)
        return q-q.transpose(0,1,3,2,4)+q.transpose(0,1,3,4,2)+q.transpose(0,3,1,2,4)-q.transpose(0,3,1,4,2)+q.transpose(0,3,4,1,2)
    Z=0.0
    fs=series(up(f),Z*up(f),Z*up(f),h,lambda w:af(w,h)); A3=lambda w:asw(w,h,3)
    n=nr(fs,1/8); cr=lambda a,b:np.einsum('kbac,kabc->k',a,b)/4
    n=n+np.array([cr(fs[0],fs[0]),2*cr(fs[0],fs[1]),2*cr(fs[0],fs[2])+cr(fs[1],fs[1])])
    n=n+nr(series(up(H),H1,Z*H1,h,A3),1/24)
    r=nr(series(up(F2),g2,Z*g2,h,lambda w:asw(w,h,2)),1/8)+nr(series(up(F4),g4+w22(B,up(F2)),w22(B,g2),h,lambda w:asw(w,h,4)),1/96)
    J=nr(series(up(j),Z*up(j),Z*up(j),h,A3),1/6); s1=J[1]/2; s2=(J[2]-s1**2)/2
    tr=np.einsum('kii->k',h); o=np.zeros((3,K)); O=np.ones(K)
    for q,c in ((n,2*d),(r,4*d+tr),(np.array([-t4/2*O,0*O,0*O]),3*d-tr/2+h[:,E,E]),(T/2*np.array([O,s1,s2]),3*d+tr/2)):
        o+=np.array([q[0],q[1]+c*q[0],q[2]+c*q[1]+c*c/2*q[0]])
    o[2]*=2; return o
IU=[(i,k) for i in range(33) for k in range(i+1,33)]
WW=np.vstack([np.eye(33)]+[np.eye(33)[i]+np.eye(33)[k] for i,k in IU])
def hess(P):
    o=quad(P,WW); Q=np.diag(o[2][:33]).copy(); s=o[2][:33]
    for m,(i,k) in enumerate(IU): Q[i,k]=Q[k,i]=(o[2][33+m]-s[i]-s[k])/2
    return o[0][0],o[1][:33],Q
def spec(Q): 
    k=KIN**-.5; return np.linalg.eigvalsh(k[:,None]*Q*k)
def arr(P):
    f,H,F2,F4,t4,T,j=P; return farr(f),full(H,3),full(F2,2),full(F4,4),float(t4),float(T),full(j,3)
