# Reader 1, repaired package reader2 (24 Dec 2026; branch n1 of reader1 used a broken projection): independent test of the scalar mass operator used in CLAIM.md. Own 56 of E7, own matvec of eq. (4.40) of arXiv:2009.03347 (no reordering of T T).
# Tests: (G) gauge invariance: M Pi^T L = 0 for every L with T_A L_A = 0 (spin-1 Goldstone modes); this fixes the linear term with no use of any printed spectrum.
#        (S) SO(8) point, S^7, levels 1 and 2 (Delta = (n+2)/2, (n+4)/2, ...).   (N1) N = 1 G2 point, S^6, levels 1, 2: (1.1) of arXiv:2012.05249, d = 6, alpha 5/6, beta 5/4.
#        (V) each vacuum, levels 1 and 2: dense (4.40) on ker Pi and A on everything; the lemma identity on a random element; smallest eigenvalue of Q with the parameters of the claim.
# usage: check.py so8 | n1 | vac KEY        n1light (level 1 only)        floating point
import numpy as np, itertools as it, json, sys, time
from scipy.linalg import expm, null_space
t0=time.time(); say=lambda *a: print('[%.2f]'%(time.time()-t0),*a,flush=True); rng=np.random.default_rng(7)
PR=list(it.combinations(range(8),2)); K={p:k for k,p in enumerate(PR)}
def D(L):          # delta v_ij = L_i^k v_kj + L_j^k v_ik ; dual on the upper 28
    A=np.zeros((28,28))
    for r,(i,j) in enumerate(PR):
        for k in range(8):
            for a,b,c in ((k,j,L[i,k]),(i,k,L[j,k])):
                if c and a!=b: A[r,K[min(a,b),max(a,b)]]+=c*(1 if a<b else -1)
    Z=0*A; return np.block([[A,Z],[Z,-A.T]])
def sgn(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def FF(q,o):       # symmetric generator of the 4-form e_q + o * dual
    A=np.zeros((28,28)); r=tuple(k for k in range(8) if k not in q); e=o*sgn(q+r)
    for s,f in ((q,1),(r,e)):
        for a in it.combinations(range(4),2):
            b=tuple(k for k in range(4) if k not in a); A[K[s[a[0]],s[a[1]]],K[s[b[0]],s[b[1]]]]+=f*sgn(a+b)
    Z=0*A; return np.block([[Z,A],[A,Z]])
def u8(i,j): m=np.zeros((8,8)); m[i,j]=1; return m
def pbasis(o):
    B=[D(u8(i,j)+u8(j,i)) for i,j in PR]+[D(np.diag([1.]*k+[-k]+[0.]*(7-k))) for k in range(1,8)]+[FF(q,o) for q in it.combinations(range(8),4) if 7 in q]
    return np.array([b/np.linalg.norm(b) for b in B])
Om=np.block([[np.zeros((28,28)),np.eye(28)],[-np.eye(28),np.zeros((28,28))]])
def emb(kind):
    X=np.zeros((56,56,56))
    for m,(a,b) in enumerate(PR):
        if b<7 or kind=='so8': X[m]=D(u8(a,b)-u8(b,a))
        else: X[m]=D(u8(a,7)); X[28+m]=-X[m]
    L=X@Om; lin=abs(sum(L.transpose(p) for p in it.permutations(range(3)))).max(); quad=max(abs(X[m]@X[n]-X[n]@X[m]+np.tensordot(X[m,n],X,1)).max() for m,n in ((0,1),(0,6),(6,12),(3,35),(40,2),(34,6))); return X,lin,quad
def harm(n,d):     # T_ab = y_a d_b - y_b d_a on traceless degree-n polynomials in d variables, orthonormal (Fischer) basis
    st=list(it.combinations_with_replacement(range(d),n)); ix={s:k for k,s in enumerate(st)}; T=[]
    for a,b in it.combinations(range(d),2):
        t=np.zeros((len(st),)*2)
        for s,k in ix.items():
            for p,q,f in ((a,b,1),(b,a,-1)):
                if q in s: l=list(s); l.remove(q); m=l.count(p); l=tuple(sorted(l+[p])); t[ix[l],k]+=f*np.sqrt(s.count(q)*(m+1))
        T.append(t)
    T=np.array(T); C=-np.einsum('mab,mbc->ac',T,T); w,U=np.linalg.eigh(C); U=U[:,abs(w-n*(n+d-2))<1e-8]; return np.einsum('ax,mab,by->mxy',U,T,U,optimize=True)
class Pt:
    def __init__(s,X,S,B,d):
        s.B=B; Si=np.linalg.inv(S); Y=np.tensordot(Si,X,1); Y=np.einsum('bn,anp->abp',Si,Y,optimize=True)@S; s.Y=Y; s.V=(np.sum(Y*Y)+7*np.sum(Y*Y.transpose(0,2,1)))/672; s.L2=-1.5/s.V
        rot=[K[p] for p in it.combinations(range(d),2)]; R=Si[:,rot]; s.R=R; s.G=R.T@R; BB=B.reshape(70,-1); g=1/7
        E=Y.reshape(56,-1); q1=E@Y.transpose(0,2,1).reshape(56,-1).T; F=Y.transpose(1,0,2).reshape(56,-1); H=Y.transpose(2,0,1).reshape(56,-1); q=q1+g*(E@E.T+F@F.T+H@H.T)
        M=np.tensordot((q@B).transpose(0,1,2).reshape(70,-1),BB,(1,1))
        Bi=B; c1=np.tensordot(np.tensordot(Bi,Y,(1,0)),Y,((1,3),(0,2))) # P_AB X_AC^E X_BD^E -> [I,C,D]
        c2=np.tensordot(np.tensordot(Bi,Y,(1,0)),Y,((1,2),(0,1))); c3=np.tensordot(np.tensordot(Bi,Y,(1,1)),Y,((1,2),(1,0)))
        m=2*g*(c1-c2-c3).reshape(70,-1)@BB.T; s.M0=(M+M.T)/2+(m+m.T)/2
        s.P0=np.tensordot(Y,B,((1,2),(1,2))); s.L=np.einsum('am,iad->mid',R,B,optimize=True)       # L[m,I,D]
        Xm=np.tensordot(R,Y,(0,0)); s.Na=np.einsum('mxi,jx->mij',np.array([(x.T@B).reshape(70,-1).T for x in Xm]),BB,optimize=True)      # X_CA^B P_AD,I P_BD,J
        Xn=np.tensordot(Y,R,(2,0)).transpose(2,0,1); s.Nc=np.einsum('mxi,jx->mij',np.array([(x.T@B).reshape(70,-1).T for x in Xn]),BB,optimize=True)   # X_AB^C P_AD,I P_BD,J
        s.N1=np.einsum('ai,mja->mij',s.P0,s.L,optimize=True)                                         # X_AC^D P_CD,I  P_AB,J (index B with T)
    def grad(s): Y=s.Y; q=(Y+7*Y.transpose(0,2,1))/336; return np.array([np.sum((-np.tensordot(p,Y,1)-np.einsum('bn,anp->abp',p,Y)+Y@p)*q) for p in s.B])
    def form(s,T,tau):   # returns matvec of (4.40) and of Pi, Pi^T ; T_{A,OmSi} is read as tau * (matrix of T_A)
        def ap(N,u): return np.einsum('mix,mxy->iy',np.tensordot(N,u,1),-T,optimize=True)             # N^m T_m u   (T antisymmetric)
        n=-4*tau*(s.N1.transpose(0,1,2)+s.Na.transpose(0,2,1)); n=(n-n.transpose(0,2,1))/2
        def M(u):
            r=s.M0@u+ap(n,u); tu=np.einsum('mxy,iy->mix',T,u,optimize=True); r=r-np.einsum('mxy,miy->ix',T,np.tensordot(s.G,tu,1),optimize=True)
            e=np.einsum('mjd,jy->mdy',s.L,u,optimize=True); te=np.einsum('nxy,mdy->nmdx',T,e,optimize=True); te=np.einsum('mxy,nmdy->ndx',T,te,optimize=True); return r+24*np.einsum('nid,ndx->ix',s.L,te,optimize=True)
        def Pi(u): return s.P0@u+12*tau*np.einsum('mia,mix->ax',s.L,np.einsum('mxy,iy->mix',T,u,optimize=True),optimize=True)
        def Pt(l): return s.P0.T@l-12*tau*np.einsum('mia,max->ix',s.L,np.einsum('mxy,ay->max',T,l,optimize=True),optimize=True)
        s.ap=ap; return M,Pi,Pt
def kill(R,T,l):          # projection of l_A on T_A l_A = 0
    C=np.einsum('mn,mxy,nyz->xz',R.T@R,T,T,optimize=True); d=np.einsum('am,mxy,ay->x',R,T,l,optimize=True); return l-np.einsum('am,mxy,y->ax',R,T,np.linalg.solve(C,d),optimize=True)
def gauge(name,P,n,d):
    T=harm(n,d); out=[]
    for tau in (-1,1):
        M,Pi,Pt=P.form(T,tau); l=rng.normal(size=(56,T.shape[1])); z=kill(P.R,T,l); u=Pt(z); x=rng.normal(size=T.shape[1]); w=Pt(np.einsum('am,mxy,y->ax',P.R,T,x,optimize=True)); out.append('tau %+d: spin-1 |M Pi^T L|/|Pi^T L| = %.1e, spin-2 %.1e'%(tau,np.linalg.norm(M(u))/np.linalg.norm(u),np.linalg.norm(M(w))/np.linalg.norm(w)))
        if tau==-1:   # M = M0' + M2 + (a X_CA^B + b X_AB^C) P_AD,I P_BD,J T_C - Pi^T Pi/6 with free a, b : gauge invariance decides
            as_=lambda N:(N-N.transpose(0,2,1))/2; tu=np.einsum('mxy,iy->mix',T,u,optimize=True); r0=(P.M0+P.P0.T@P.P0/6)@u-np.einsum('mxy,miy->ix',T,np.tensordot(P.G,tu,1),optimize=True)-Pt(Pi(u))/6
            a1=P.ap(as_(P.Na),u); a2=P.ap(as_(P.Nc),u); c,res,_,_=np.linalg.lstsq(np.stack([a1.ravel(),a2.ravel()],1),-r0.ravel(),rcond=None); out.append('gauge invariance gives (a,b) = (%.6f, %.6f), rel. residual %.1e'%(c[0],c[1],np.linalg.norm(r0+c[0]*a1+c[1]*a2)/np.linalg.norm(r0)))
    say('(G)',name,'level',n,'; '.join(out))
def c2(p,q): return p*(p+5)/3+q*(q+3)+p*q
def so8():
    X8,l,q=emb('so8'); B=pbasis(1); P=Pt(X8,np.eye(56),B,8); say('constraints',l,q,'SO(8): V',P.V,'gradient',abs(P.grad()).max()); ok=1
    for n,dims in ((1,(112,224)),(2,(294,840,300,35,1))):
        T=harm(n,8); MM,PP=mats(P,T); Z,r,_=kernel(PP); e=np.linalg.eigvalsh(Z.T@((MM+MM.T)/2)@Z)*P.L2; kn=np.sort(np.repeat([((n+2*k)/2)*((n+2*k)/2-3) for k in range(1,len(dims)+1)],dims)); dev=abs(e-kn).max() if len(e)==len(kn) else 9.; ok&=dev<1e-7; say('(S) SO(8) level',n,'rank Pi',r,'physical',len(e),'worst deviation with multiplicities %.1e'%dev,tab(e))
    print('RESULT so8','ok' if ok else 'FAILED')
DIM={(0,0):1,(1,0):7,(0,1):14,(2,0):27,(1,1):64,(3,0):77,(0,2):77,(4,0):182,(2,1):189}
# physical scalars of the N = 1 G2 point: CHIRAL (Delta = E0, E0+1) and VEC (Delta = E0 + 1/2) multiplets, Tables 8 and 9 of arXiv:2012.05249; same content from counting: CHIRAL = (27+1-14) x [n,0], VEC = 14 x [n,0]
MULT={1:dict(chiral=[(0,1),(1,0),(3,0)],vec=[(1,0),(1,1),(2,0)]),2:dict(chiral=[(0,0),(0,2),(1,1),(2,0),(2,0),(4,0)],vec=[(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)])}
def known(n):
    e=[]
    for r in MULT[n]['chiral']: E=1+(6+5/6*n*(n+5)-1.25*c2(*r))**.5; e+=[E*(E-3)]*DIM[r]+[(E+1)*(E-2)]*DIM[r]
    for r in MULT[n]['vec']: E=1.5+(21/4+5/6*n*(n+5)-1.25*c2(*r))**.5; e+=[E*(E-3)]*DIM[r]
    return np.sort(e)
def mats(P,T,tau=-1):      # dense (4.40) and Pi, from the same matvecs as the gauge test
    M,Pi,_=P.form(T,tau); d=T.shape[1]; MM=np.empty((70*d,70*d)); PP=np.empty((56*d,70*d)); e=np.zeros((70,d))
    for k in range(70*d): e.flat[k]=1; MM[:,k]=M(e).ravel(); PP[:,k]=Pi(e).ravel(); e.flat[k]=0
    return MM,PP
def kernel(PP): w,U=np.linalg.eigh(PP.T@PP); r=int((w>1e-8*w[-1]).sum()); return U[:,:PP.shape[1]-r],r,w
def tab(e): u,c=np.unique(np.round(e,5)+0.0,return_counts=True); return ' '.join('%gx%d'%z for z in zip(u,c))
def n1point():
    X,l,q=emb('iso7'); B=pbasis(1); P=Pt(X,expm(np.tensordot(np.array(json.load(open('points_reader2.json'))['n1']['phi']),B,1)),B,7)
    say('N=1 G2 point z = 2^(-7/3)(1 + i sqrt 15): V',P.V,'expected',-2**(28/3)*3**.5/5**2.5/4,'gradient %.1e'%abs(P.grad()).max()); return P
def trace(P,T,MM,PP,steps=14):    # the route of reader1 (n1): conjugate gradients without a stop at stagnation + Krylov; prints where it breaks
    M,Pi,Pt_=P.form(T,-1); Z,_,_=kernel(PP); hist=[]
    def cg(u,k=400):
        b=Pi(u); rel=np.linalg.norm(b)/np.linalg.norm(u); x=0*b
        if (b*b).sum()<1e-24*(u*u).sum(): hist.append((rel,0,0,0,0,0)); return u
        r=b.copy(); p=r.copy(); rr=(r*r).sum(); r0=rr; lo=1; m=0
        for m in range(1,k+1):
            q=Pt_(p); a=rr/(q*q).sum(); x+=a*p; r-=a*Pi(q); n=(r*r).sum(); lo=min(lo,(n/r0)**.5)
            if n<1e-28*r0: break
            p=r+n/rr*p; rr=n
        v=u-Pt_(x); ex=(Z@(Z.T@u.ravel())).reshape(u.shape); hist.append((rel,m,lo,(n/r0)**.5,np.linalg.norm(x),np.linalg.norm(v-ex)/np.linalg.norm(u))); return v
    u=cg(rng.normal(size=(70,T.shape[1]))); Q=[u/np.linalg.norm(u)]; say('step 0: |Pi u|/|u| %.1e, CG iterations %d, smallest residual %.1e, last residual %.1e, |x| %.1e, error against the exact projection %.1e'%hist[-1])
    for s in range(1,steps+1):
        w=cg(P.L2*M(Q[-1]))
        for _ in range(2):
            for q in Q: w=w-(q*w).sum()*q
        n=np.linalg.norm(w); say('step %d: |Pi u|/|u| %.1e, CG iterations %d, smallest residual %.1e, last residual %.1e, |x| %.1e, projection error %.1e; Krylov remainder |w| %.1e, |Pi w|/|w| %.1e'%((s,)+hist[-1]+(n,np.linalg.norm(Pi(w))/n))); Q.append(w/n)
        if n<1e-6: say('Krylov space complete: %d distinct masses'%s); break
def n1(levels,tr=1):
    P=n1point(); ok=1
    for n in levels:
        T=harm(n,7); MM,PP=mats(P,T); Z,r,_=kernel(PP); e=np.linalg.eigvalsh(Z.T@((MM+MM.T)/2)@Z)*P.L2; kn=known(n); dev=abs(e-kn).max() if len(e)==len(kn) else 9.; ok&=dev<1e-7
        say('(N1) level',n,'rank Pi',r,'physical',len(e),'expected',len(kn),'worst deviation over the full list with multiplicities %.1e'%dev,'| lowest A %.5f'%(np.linalg.eigvalsh((MM+MM.T)/2+PP.T@PP/6)[0]*P.L2)); say('  computed',tab(e)); say('  known   ',tab(kn))
        say('  M maps ker Pi into ker Pi: |Pi M Z|/(|Pi||M|) = %.1e'%(np.linalg.norm(PP@(MM@Z),2)/np.linalg.norm(PP,2)/np.linalg.norm(MM,2)))
        as_=lambda N:(N-N.transpose(0,2,1))/2; A0=np.kron(P.M0+P.P0.T@P.P0/6,np.eye(T.shape[1]))-np.kron(np.eye(70),np.einsum('mn,mxy,nyz->xz',P.G,T,T,optimize=True))
        for a,b,name in ((-4,24,'FORMULA.md'),(-4,-48,'(7) of 2011.06600 as printed'),(4,-24,'sign of T reversed')):
            NN=sum(np.kron(a*as_(P.Na)[m]+b*as_(P.Nc)[m],T[m]) for m in range(21)); f=np.linalg.eigvalsh(Z.T@(A0+NN)@Z)*P.L2; dv=abs(f-kn).max(); ok&=(dv<1e-7)==(b==24); say('  reordered form with (a,b) = (%d,%d), %s: deviation %.1e, lowest %.5f'%(a,b,name,dv,f[0]))
        if tr and n==1: trace(P,T,MM,PP)
        if n==1: gauge('N=1 G2',P,n,7)
    print('RESULT n1 levels',levels,'ok' if ok else 'FAILED')
def one(key):
    J=json.load(open('points_reader2.json'))[key]; X,l,q=emb('iso7'); B=pbasis(1); P=Pt(X,expm(np.tensordot(np.array(J['phi']),B,1)),B,7); L2=P.L2; say(key,'V',P.V,'gradient',abs(P.grad()).max(),'lemma parameters',J['lemma'],'l0',J['l0'])
    as_=lambda N:(N-N.transpose(0,2,1))/2; N=L2*as_(-4*P.Na+24*P.Nc); G=L2*P.G; A0=L2*(P.M0+P.P0.T@P.P0/6); t,ph,s=J['lemma']; l0=J['l0']
    rp=list(it.combinations(range(7),2)); pos={p:i for i,p in enumerate(rp)}; R7=np.array([u8(a,b)[:7,:7]-u8(b,a)[:7,:7] for a,b in rp]); cs=np.array([[[-np.trace((a@b-b@a)@c)/2 for c in R7] for b in R7] for a in R7]); w4=np.zeros((21,21))
    for a,b,c,d in it.combinations(range(7),4):
        z=((pos[a,b],pos[c,d],1),(pos[a,c],pos[b,d],-1),(pos[a,d],pos[b,c],1)); cf=-sum(e*G[i,j] for i,j,e in z)/3
        for i,j,e in z: w4[i,j]=w4[j,i]=t*cf*e
    KK=np.kron(G+w4-s*np.eye(21),np.eye(70))+ph*np.einsum('ijk,kab->iajb',cs,N,optimize=True).reshape(1470,1470); Q=np.zeros((1540,1540)); Q[:70,:70]=A0+(2.25+s*l0*(l0+5))*np.eye(70); Q[70:,70:]=KK; Q[:70,70:]=(1+5*ph)*N.transpose(1,0,2).reshape(70,1470)/2; Q[70:,:70]=Q[:70,70:].T
    say('Q asymmetry %.1e, smallest eigenvalue of Q %.6f'%(abs(Q-Q.T).max(),(qm:=np.linalg.eigvalsh(Q)[0]))); res=[]
    for n in (1,2):
        T=harm(n,7); d=T.shape[1]; gauge(key,P,n,7); M,Pi,Pt_=P.form(T,-1); MM=np.empty((70*d,70*d)); PP=np.empty((56*d,70*d)); e=np.zeros((70,d))
        for k in range(70*d): e.flat[k]=1; MM[:,k]=M(e).ravel(); PP[:,k]=Pi(e).ravel(); e.flat[k]=0
        MM*=L2; C=PP.T@PP; w,U=np.linalg.eigh(C); r=int((w>1e-8*w[-1]).sum()); Z=U[:,:70*d-r]; phm=np.linalg.eigvalsh(Z.T@((MM+MM.T)/2)@Z); A=(MM+MM.T)/2+L2*C/6; am=np.linalg.eigvalsh(A)[0]
        u=rng.normal(size=70*d); w=np.einsum('mxy,iy->mix',T,u.reshape(70,d),optimize=True).reshape(1470,d); uw=np.concatenate([u.reshape(70,d),w]); v1=u@A@u+2.25*u@u; v2=(uw*(Q@uw)).sum()+s*(n*(n+5)-l0*(l0+5))*(u@u)
        say('(V)',key,'level',n,'asymmetry %.1e'%abs(MM-MM.T).max(),'rank Pi',r,'= 28 *',r/28,'physical',70*d-r,'lowest physical masses',np.round(phm[:4],5),'lowest A %.5f'%am,'lemma identity %.12g %.12g'%(v1,v2)); res.append(abs(v1-v2)<1e-7*abs(v1) and phm[0]>=am-1e-8 and am>-2.25)
    print('RESULT vac',key,'ok' if all(res) and qm>0 else 'FAILED')
if __name__=='__main__':
    m=sys.argv[1] if len(sys.argv)>1 else ''
    if m=='so8': so8()
    elif m=='n1': n1((1,2))
    elif m=='n1light': n1((1,))
    elif m=='vac': one(sys.argv[2])
    else: sys.exit('usage: check.py so8 | n1 | vac KEY')
