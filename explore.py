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
    for s2 in (.25,-.25):
        r=[float(Vpot(X,expm(s2*sum(np.log(zz[i].imag)*Hc[i] for i in range(7))))[0]/VN1(1j*zz.imag)) for zz in (zr,zq)]; say('x = 0 test: s2',s2,'V/VN1',r) if dr else None
for dr,s2 in ((1,.25),(0,-.25)):
    up=1; E=[nil(i,up,dr) for i in range(7)]; Dg=[expm(s2*sum(np.log(zz[i].imag)*Hc[i] for i in range(7))) for zz in (zr,zq)]
    for sg in itertools.product((1,-1),repeat=7):
        r=float(Vpot(X,expm(sum(sg[i]*zr[i].real*E[i] for i in range(7)))@Dg[0])[0]/VN1(zr))
        if abs(r-1)<1e-9:
            r2=float(Vpot(X,expm(sum(sg[i]*zq[i].real*E[i] for i in range(7)))@Dg[1])[0]/VN1(zq)); say('match: dir',dr,'s2',s2,'signs',sg,'V/VN1',r,r2)
            if abs(r2-1)<1e-9: good.append((up,1,s2,dr,list(sg)))
say('number of good sign choices',len(good))
if not good: sys.exit('no sign choice reproduces the superpotential')
ops.UP,ops.SX,ops.S2,ops.DIR,ops.SGN=good[0]; json.dump(good[0],open('signs.json','w'))
def build(S): return data(X,S,ops.UP)
Z={k:newtonvac(np.array([a+1j*b for a,b in VAC[k]]))[0] for k in VAC}
# normalisation: L^2 = -3/(2V), first term 24 Hess V + Pi0^T Pi0/6, M2 = -T_C T_C, linear term -4 Na + 24 Nc + q Q1 (from (4.40) of 2009.03347 plus Pi^T Pi/6)
def mass(d,q):
    L2=-1.5/d['V']; return (24*d['H']+d['Pi0'].T@d['Pi0']/6)*L2,d['G']*L2,(d['N']+q*d['Q1'])*L2,L2
d=build(point(Z['G2'],X)); VG=d['V']; M0,G,N,L2=mass(d,0); say('SELF-CHECK G2: V %.8f (printed L^2 table value %.6f, -3/V = %.6f)'%(VG,L2T['G2'],-3/VG),'grad',abs(d['grad']).max())
say('  Hessian masses (want 6 x2, 0 x14, -1 x54):',np.unique(np.round(np.linalg.eigvalsh(24*d['H'])*L2,5)+0.0,return_counts=True)); say('  first term of (6) (want 6 x2, 3 x14, -1 x54):',np.unique(np.round(np.linalg.eigvalsh(M0),5)+0.0,return_counts=True))
res=[]
for sgn in (1,-1):
    st,T=fock(1,sgn); T1=np.array([a.toarray() for a in T]); M2=-np.einsum('ij,iab,jbc->ac',G,T1,T1)
    for q in (0,-8,8,-4,4):
        N=mass(d,q)[2]; e=np.linalg.eigvalsh(np.kron(M0,np.eye(7))+np.kron(np.eye(70),M2)+np.einsum('mij,mab->iajb',N,T1).reshape(490,490)); dev=max(min(abs(x-y) for y in (0,1.5,5,6,9,12)) for x in e); u,c=np.unique(np.round(e,4)+0.0,return_counts=True); res.append((dev,-sgn,q)); say('  sgn',sgn,'q',q,'dev %.1e'%dev,'level 1 (want 0x154 1.5x128 5x108 6x56 9x42 12x2):',' '.join('%gx%d'%z for z in list(zip(u,c))[:16]))
dev,SG,KS=min(res); SG=-SG; say('CHOSEN sgn %d q %d dev %.2e'%(SG,KS,dev)); json.dump(dict(sgn=SG,q=KS),open('const.json','w'))
if dev>1e-6: sys.exit('G2 spectrum at level 1 not reproduced')
if '--test' in sys.argv: sys.exit()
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
import lemma as LM
F4=LM.F4
f3=fock(3)[1]
say('4-form relation on P_3',max(abs(sum(w[i,j]*(f3[i]@f3[j]) for i in range(21) for j in range(21) if w[i,j])).max() for w in F4))
def lemma(k,M0,G,N):
    best=LM.scan(M0,G,N); json.dump(best,open('lemma_%s.json'%k,'w'))
    say(k,'lemma: margin by l0 (positive = all levels >= l0 stable)',{l:round(v[0],3) for l,v in sorted(best.items())},'(margin,t,phi,s) at first positive',next(((l,)+tuple(round(x,4) for x in v) for l,v in sorted(best.items()) if v[0]>0),None))
def analyse(k,S,z=None):
    d=build(S); M0,G,N,L2=mass(d,KS)
    w=np.linalg.eigvalsh(24*d['H']*L2); u,c=np.unique(np.round(w,5)+0.0,return_counts=True)
    say('=====',k,'V %.7f'%(d['V']/VG*-2**(16/3)/3**.5),'grad %.1e'%abs(d['grad']).max(),'-3/V %.6f, table'%(-3/d['V']),L2T.get(k)); print('   level 0:',' '.join('%gx%d'%(a,b) for a,b in zip(u,c)))
    if (k in L2T and abs(-3/d['V']-L2T[k])>2e-6) or abs(d['grad']).max()>1e-7: sys.exit('point '+k+' is not the printed vacuum: V or gradient wrong')
    nu2=np.linalg.eigvalsh(-np.einsum('iab,ij,jbc->ac',N,np.linalg.inv(G),N))[-1]; gl=np.linalg.eigvalsh(G)
    T1=np.array([a.toarray() for a in FO[1][1]]); A=np.kron(M0,np.eye(7))+np.kron(np.eye(70),-np.einsum('ij,iab,jbc->ac',G,T1,T1))+np.einsum('mij,mab->iajb',N,T1).reshape(490,490)
    b=[]
    P0=np.kron(d['Pi0'],np.eye(7)); P1=np.einsum('mai,mxy->axiy',d['Pi1'],T1).reshape(392,490)
    for f in (-24,-12,-6,-3,3,6,12,24):
        Pi=P0+f*P1; q=Pi.T@(Pi@Pi.T); a=A@Pi.T; cc=np.sum(a*q)/np.sum(q*q); b.append((float(np.linalg.norm(a-cc*q)/np.linalg.norm(a)),f,float(cc),float(cc/L2)))
    say('nu^2 %.4f, G eigenvalues %.5f..%.5f'%(nu2,gl[0],gl[-1]),'Goldstone identity best (rel err, factor, c, c/L2):',min(b))
    lemma(k,M0,G,N)
    rg=np.random.default_rng(3); T=f3; u=rg.normal(size=(70,T[0].shape[0])); w=np.array([(t@u.T).T for t in T]); t_,ph=.7,-.13      # test of the identity behind the lemma on a random element of 70 (x) P_3
    K,N1=LM.Qparts(G,N,t_,ph); lhs=np.sum(u*(M0@u))+np.einsum('ij,iab,jab->',G,w,w)+sum(np.sum(u*(N[i]@w[i])) for i in range(21))
    ww=w.reshape(1470,-1); rhs=np.sum(u*(M0@u))+np.sum(ww*(K@ww))+sum(np.sum(u*(N1[i]@w[i])) for i in range(21)); say(k,'lemma identity on a random element: ',float(lhs),float(rhs),'difference %.1e'%abs(lhs-rhs)); assert abs(lhs-rhs)<1e-7*abs(lhs)
    for n in range(1,NMAX+1):
        op,M2=operator(M0,G,N,n); T=FO[n][1]; D=M2.shape[0]; C=n*(n+5)*sp.identity(D)+sum(t@t for t in T)   # zero on level n, positive on lower levels
        g=eigsh(M2+3*C,k=1,which='SA',return_eigenvectors=False,tol=1e-8) if n>2 else np.linalg.eigvalsh((M2+3*C).toarray())[:1]
        full=LinearOperator((70*D,70*D),matvec=lambda v: op.matvec(v)+2*(C@v.reshape(70,D).T).T.ravel(),dtype=float)
        full10=LinearOperator((70*D,70*D),matvec=lambda v: full.matvec(v)+10*v,dtype=float); e=np.sort(eigsh(full10,k=4,which='SA',return_eigenvectors=False,tol=1e-7,ncv=40))-10
        say(k,'level %d'%n,'smallest graviton mass^2 L^2 %.5f'%g[0],'lowest eigenvalues of A L^2',np.round(e,5),'BELOW BOUND' if e[0]<-2.25 else '')
    np.savez('data_%s.npz'%k,M0=M0,G=G,N=N,L2=L2,S=S,z=np.array(z) if z is not None else 0,SG=SG)
for k in KEYS:
    if k in Z: analyse(k,point(Z[k],X),Z[k]); print('   z',np.round(Z[k],8))
    elif os.path.exists('S_%s.npy'%k): analyse(k,np.load('S_%s.npy'%k))
    else: say(k,'not found')
say('DONE')
