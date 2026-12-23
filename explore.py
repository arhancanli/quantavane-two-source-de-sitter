# fixes signs and normalisations on the G2 point, then: level 0 spectra, Goldstone identity, lemma constants, smallest eigenvalue level by level
import ops, sys, time, json, os
from ops import *
from scipy.sparse.linalg import LinearOperator, eigsh
T0=time.time(); say=lambda *a: print('[%.0f]'%(time.time()-T0),*a,flush=True)
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 7; KEYS=sys.argv[2:] or ['G2','a','b','c','d','e','f']
X=Xtensor(1.0)
rng=np.random.default_rng(1); zr=rng.normal(size=7)*.5+1j*np.exp(rng.normal(size=7)*.3); zq=rng.normal(size=7)*.5+1j*np.exp(rng.normal(size=7)*.3)
Hc=[sl8(np.diag(ci[i])) for i in range(7)]; good=[]
for dr in (1,0):
  for up in (1,-1):
    E=[nil(i,up,dr) for i in range(7)]
    say('dir',dr,'up',up,'[h,e]/e',[float(round(np.sum((Hc[i]@E[i]-E[i]@Hc[i])*E[i])/np.sum(E[i]**2),3)) for i in range(7)],'comm',max(abs(E[i]@E[j]-E[j]@E[i]).max() for i in range(7) for j in range(7)))
    for sx in (1,-1):
        for s2 in (.25,-.25):
            r=[]
            for zz in (zr,zq):
                S=expm(sx*sum(zz[i].real*E[i] for i in range(7)))@expm(s2*sum(np.log(zz[i].imag)*Hc[i] for i in range(7))); r.append(float(Vpot(X,S)[0]/VN1(zz)))
            say('dir',dr,'up',up,'sx',sx,'s2',s2,'V/VN1',r)
            if abs(r[0]/r[1]-1)<1e-9: good.append((up,sx,s2,dr))
say('good sign choices',good)
if not good:
    for dr in (1,0):
        for up in (1,-1):
            E=[nil(i,up,dr) for i in range(7)]
            for s2 in (.25,-.25):
                D=[expm(s2*sum(np.log(zz[i].imag)*Hc[i] for i in range(7))) for zz in (zr,zq)]
                for sg in itertools.product((1,-1),repeat=7):
                    r=[float(Vpot(X,expm(sum(sg[i]*zz[i].real*E[i] for i in range(7)))@d)[0]/VN1(zz)) for zz,d in zip((zr,zq),D)]
                    if abs(r[0]/r[1]-1)<1e-7: say('individual signs work:',dr,up,s2,sg,r)
    sys.exit('no sign choice reproduces the superpotential')
ops.UP,ops.SX,ops.S2,ops.DIR=good[0]; json.dump(good[0],open('signs.json','w'))
def build(S): return data(X,S,ops.UP)
Z={k:newtonvac(np.array([a+1j*b for a,b in VAC[k]]))[0] for k in VAC}
Sg=point(Z['G2'],X,*good[0]); d=build(Sg); L2=L2T['G2']; VG=d['V']; w=np.linalg.eigvalsh(d['H'])
SC=6/(w[-1]*L2); say('G2: V',VG,'grad',abs(d['grad']).max(),'level 0 masses',np.unique(np.round(w*SC*L2,4)),'SC',SC)
res=[]
for sgn in (1,-1):
    st,T=fock(1,sgn); T1=np.array([a.toarray() for a in T]); M2=-np.einsum('ij,iab,jbc->ac',d['G'],T1,T1); m2=np.linalg.eigvalsh(M2)*L2; KAP=3/m2.mean()
    NT=np.einsum('mij,mab->iajb',d['N'],T1).reshape(490,490); base=np.kron(d['H']*SC,np.eye(7))+np.kron(np.eye(70),M2*KAP)
    # second moment fixes |k|: trace of A^2 over 7 x 70 from the closed formula (18): eigenvalue 12-1.5 C with multiplicities of 7x(2x27+2x7+2x1)
    want=2*(77*0**2+64*1.5**2+27*5**2+14*6**2+7*9**2)+2*(27*5**2+14*6**2+7*9**2+12**2)+2*7*9**2
    k2=(want-np.sum(base*base)*L2**2)/(np.sum(NT*NT)*L2**2)
    for k in (np.sqrt(abs(k2)),-np.sqrt(abs(k2))):
        e=np.linalg.eigvalsh(base+k*NT)*L2; dev=max(min(abs(x-y) for y in (0,1.5,5,6,9,12)) for x in e); res.append((dev,sgn,k,KAP)); say('sgn',sgn,'k',k,'kap',KAP,'spin 2 spread',np.ptp(m2),'dev from (18) at level 1',dev)
dev,SG,KN,KAP=min(res); CV=L2*VG/(-6); say('constants a=SC*L2V/(-6) %.10f, b %.10f, k %.10f (rationals expected)'%(SC*CV,KAP*CV,KN*CV)); json.dump(dict(a=SC*CV,b=KAP*CV,k=KN*CV,sgn=SG),open('const.json','w')); say('CHOSEN sgn %d KN %.10f KAP %.10f SC %.10f dev %.2e'%(SG,KN,KAP,SC,dev))
FO={n:fock(n,SG) for n in range(NMAX+1)}
def operator(M0,G,N,n):
    st,T=FO[n]; D=len(st); M2=sp.csr_matrix((D,D))
    for i in range(21):
        R=sum(G[i,j]*T[j] for j in range(21)); M2=M2-T[i]@R
    def mv(v):
        v=v.reshape(70,D); r=M0@v+(M2@v.T).T
        for i in range(21): r+=N[i]@(T[i]@v.T).T*1.0
        return r.ravel()
    return LinearOperator((70*D,70*D),matvec=mv,dtype=float),M2
pidx={p:i for i,p in enumerate(rotp)}
F4=[]
for q in itertools.combinations(range(7),4):
    w=np.zeros((21,21)); a,b,c_,d_=q
    for p1,p2,sg in (((a,b),(c_,d_),1),((a,c_),(b,d_),-1),((a,d_),(b,c_),1)): w[pidx[p1],pidx[p2]]=w[pidx[p2],pidx[p1]]=sg
    F4.append(w)
for n in (2,3): say('4-form relation on P_%d'%n,max(abs(sum(w[i,j]*(FO[n][1][i]@FO[n][1][j]) for i in range(21) for j in range(21) if w[i,j])).max() for w in F4))
def lemma(k,M0,G,N):
    pr=-sum(np.sum(w*G)/6*w for w in F4); best={}
    for t in np.linspace(0,1.2,13):
        g=G+t*pr; mu=np.linalg.eigvalsh(g)[0]
        if mu<=0: continue
        for s in mu*np.linspace(.02,.98,49):
            K=np.einsum('iab,ij,jbc->ac',N,np.linalg.inv(g-s*np.eye(21)),N,optimize=True)/4
            e0=np.linalg.eigvalsh(M0+2.25*np.eye(70)+K); 
            for l in range(3,13):
                e=np.linalg.eigvalsh(M0+(2.25+s*l*(l+5))*np.eye(70)+K)[0]
                if l not in best or e>best[l][0]: best[l]=(float(e),float(t),float(s),float(mu))
    json.dump({l:v[0] for l,v in best.items()},open('lemma_%s.json'%k,'w'))
    say(k,'lemma: margin by l0 (positive = all levels >= l0 stable)',{l:round(v[0],3) for l,v in best.items()},'parameters at first positive',next(((l,)+tuple(round(x,4) for x in v) for l,v in sorted(best.items()) if v[0]>0),None))
def analyse(k,S,z=None):
    d=build(S); L2=L2T['G2']*VG/d['V']; M0=d['H']*SC*L2; G=d['G']*KAP*L2; N=d['N']*KN*L2
    w=np.linalg.eigvalsh(M0); u,c=np.unique(np.round(w,5)+0.0,return_counts=True)
    say('=====',k,'V %.7f'%(d['V']/VG*-2**(16/3)/3**.5),'grad %.1e'%abs(d['grad']).max(),'L2 %.6f'%L2,L2T.get(k)); print('   level 0:',' '.join('%gx%d'%(a,b) for a,b in zip(u,c)))
    nu2=np.linalg.eigvalsh(-np.einsum('iab,ij,jbc->ac',N,np.linalg.inv(G),N))[-1]; gl=np.linalg.eigvalsh(G)
    T1=np.array([a.toarray() for a in FO[1][1]]); A=np.kron(M0,np.eye(7))+np.kron(np.eye(70),-np.einsum('ij,iab,jbc->ac',G,T1,T1))+np.einsum('mij,mab->iajb',N,T1).reshape(490,490)
    b=[]
    P0=np.kron(d['Pi0'],np.eye(7)); P1=np.einsum('mai,mxy->axiy',d['Pi1'],T1).reshape(392,490)
    for f in (-24,-12,-6,-3,3,6,12,24):
        Pi=P0+f*P1; q=Pi.T@(Pi@Pi.T); a=A@Pi.T; cc=np.sum(a*q)/np.sum(q*q); b.append((float(np.linalg.norm(a-cc*q)/np.linalg.norm(a)),f,float(cc),float(cc/L2)))
    say('nu^2 %.4f, G eigenvalues %.5f..%.5f'%(nu2,gl[0],gl[-1]),'Goldstone identity best (rel err, factor, c, c/L2):',min(b))
    lemma(k,M0,G,N)
    for n in range(1,NMAX+1):
        op,M2=operator(M0,G,N,n); T=FO[n][1]; D=M2.shape[0]; C=n*(n+5)*sp.identity(D)+sum(t@t for t in T)   # zero on level n, positive on lower levels
        g=eigsh(M2+3*C,k=1,which='SA',return_eigenvectors=False,tol=1e-8) if n>2 else np.linalg.eigvalsh((M2+3*C).toarray())[:1]
        full=LinearOperator((70*D,70*D),matvec=lambda v: op.matvec(v)+2*(C@v.reshape(70,D).T).T.ravel(),dtype=float)
        e=np.sort(eigsh(full,k=4,which='SA',return_eigenvectors=False,tol=1e-6,ncv=40))
        say(k,'level %d'%n,'smallest graviton mass^2 L^2 %.5f'%g[0],'lowest eigenvalues of A L^2',np.round(e,5),'BELOW BOUND' if e[0]<-2.25 else '')
    np.savez('data_%s.npz'%k,M0=M0,G=G,N=N,L2=L2,S=S,z=np.array(z) if z is not None else 0,SG=SG)
for k in KEYS:
    if k in Z: analyse(k,point(Z[k],X,*good[0]),Z[k]); print('   z',np.round(Z[k],8))
    elif os.path.exists('S_%s.npy'%k): analyse(k,np.load('S_%s.npy'%k))
    else: say(k,'not found')
say('DONE')
