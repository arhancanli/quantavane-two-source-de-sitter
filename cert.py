# certificate program 1. usage: cert.py KEY N       (levels 0..N by Cholesky on the oscillator spaces, levels >= N+1 by the lemma)
import json,sys,time,itertools
from midrad import *; import kk
from kk import P,ix,sl8,four,perm_sign,Xtensor
import scipy.sparse as sp
from math import comb
T0=time.time(); say=lambda *a: print('[%.0f]'%(time.time()-T0),*a,flush=True)
KEY=sys.argv[1]
try: J=json.load(open('points.json')); J['points'][KEY]
except (OSError,KeyError): sys.exit('cert: no point '+KEY+' in points.json, nothing to certify')
pt=J['points'][KEY]; NN=int(sys.argv[2]) if sys.argv[2]!='auto' else pt['N']; UP=J['up']; CSH=float(pt.get('shift',1e-3))
rot=[ix[(a,b)] for a in range(7) for b in range(a+1,7)]; rotp=[(a,b) for a in range(7) for b in range(a+1,7)]
def basis():
    out=[];sg=[]
    s=np.array([[1,1,1,-1,-1,-1,-1,1],[1,-1,-1,1,1,-1,-1,1],[1,-1,1,-1,1,-1,1,-1]])
    for i in range(8):
        for j in range(i+1,8): L=np.zeros((8,8)); L[i,j]=L[j,i]=1; out.append(sl8(L)); sg.append(s[:,i]*s[:,j])
    for k in range(1,8): out.append(sl8(np.diag([1.]*k+[-k]+[0.]*(7-k)))); sg.append(np.array([1,1,1]))
    for q in itertools.combinations(range(8),4):
        if 7 in q: r=tuple(k for k in range(8) if k not in q); e=perm_sign(q+r); out.append(four(q,1,UP,1)+UP*e*four(r,1,UP,1)); sg.append(s[:,q].prod(1))
    m=np.array(out); assert (m==m.transpose(0,2,1)).all(); n2=(m*m).sum((1,2)); g=np.einsum('iab,jab->ij',m,m); assert (g==np.diag(n2)).all()
    f=1/np.sqrt(n2); return I(m*f[:,None,None],4*U*abs(m)*f[:,None,None]),np.array(sg)
B,SG=basis(); X=Xtensor(1.0)
phi=np.array(pt['phi'],float); use=[0,1,2] if pt['z2']==3 else [0,1]; sector=[i for i in range(70) if (SG[i][use]==1).all()]
assert all(phi[i]==0 for i in range(70) if i not in sector); say(KEY,'sector dimension',len(sector))
gen=ein('i,iab->ab',phi,B); S=expm(gen); Si=expm(-gen); say('|S Si - 1| <=',(ein('ab,bc->ac',S,Si)-np.eye(56)).norm(),'norm S',S.norm())
Y=ein('bn,anp->abp',Si,ein('am,mnp->anp',Si,X)); Y=ein('abp,pc->abc',Y,S); Yn=Y.norm()
q=(Y+Y.T(0,2,1).scale(7.0)); q=I(q.m/672,(q.r/672+U*abs(q.m))*INF)
def dl(W,idx):
    R=[]
    for k in idx:
        p=B[k]; R.append(ein('abp,pc->abc',W,p)-ein('ax,xbc->abc',p,W)-ein('bx,axc->abc',p,W))
    return I(np.array([x.m.ravel() for x in R]),np.array([x.r.ravel() for x in R]))
V=ein('x,x->',Y.resh(-1),q.resh(-1)); say('V in',V.m-V.r,V.m+V.r)
dY=dl(Y,sector); g=ein('ix,x->i',dY,q.resh(-1)).scale(2.0); n=len(sector)
Q=lambda D: (lambda t: I(t.m/672,(t.r/672+U*abs(t.m))*INF))(D+D.resh(n,56,56,56).T(0,1,3,2).resh(n,-1).scale(7.0))
dq=dl(q,sector); h=ein('ix,jx->ij',dY,Q(dY)).scale(2.0)+ein('ix,jx->ij',dq,dY)+ein('ix,jx->ij',dY,dq)
# Newton-Kantorovich on the slice W = span of eigenvectors of the Hessian with nonzero eigenvalue (gauge directions removed)
w,E=np.linalg.eigh((h.m+h.m.T)/2); keep=abs(w)>1e-6*abs(w).max(); ng=int((~keep).sum()); E1=E[:,keep]; k1=E1.shape[1]
hs=ein('ai,ab->ib',E1,h); hs=ein('ib,bj->ij',hs,E1); gs=ein('ai,a->i',E1,g); R=np.linalg.inv(hs.m); res=(ein('ij,jk->ik',R,hs)-np.eye(k1)).norm()
eta=float(ein('ij,j->i',R,gs).norm()); nR=float(np.linalg.norm(R,2)*1.0001)   # spectral norm; 1.0001 covers its rounding
C3=8/672*Yn**2*216*1.01*float(np.linalg.norm(E1,2)*1.0001)**3; beta=nR/(1-res); et=eta/(1-res); hk=beta*C3*et
assert res<.5 and hk<.4; rho=2*et*float(np.linalg.norm(E1,2)*1.0001); assert rho<1e-6
say('gauge directions',ng,'(expected %d)'%pt['gauge'],'nonzero Hessian eigenvalues from',abs(w[keep]).min(),'to',abs(w).max(),'KANTOROVICH h =',hk,'radius',rho); assert ng==pt['gauge']
# transversality: slice directions and gauge directions span the sector (needed only if ng > 0)
if ng:
    gd=[]
    act=[m for m in list(rot)+[ix[(a,7)] for a in range(7)] ]
    for m in act:
        t=ein('ab,bc->ac',ein('ab,bc->ac',Si,X[m]),S); t=t+t.T(); t=t.scale(.5); gd.append(ein('iab,ab->i',B,t))
    GM=np.array([x.m[sector] for x in gd]); full=np.concatenate([E1.T,GM]); sv=np.linalg.svd(full,compute_uv=False)[n-1]; say('transversality singular value',sv,'errors',max(x.norm() for x in [I(x.r) for x in gd])); assert sv>1e-3
# constants: M0 = a*Hess + w*Pi0^T Pi0, M2 = -b sum T_C T_C, linear term -4 Na + 24 Nc + q Q1, all times L^2
from fractions import Fraction as F
a0,b0,l0=[float(F(J[x])) for x in ('a','b','L2V')]; q0=float(J['q'])     # L^2 = l0 / V
L2=I(l0/V.m,(abs(l0/V.m)*(V.r/abs(V.m)*1.01+2*U)))
al=range(70); H=np.zeros((70,70)); Hr=np.zeros((70,70)); chunks=[list(range(i,i+14)) for i in range(0,70,14)]
def Qn(D): t=D+D.resh(-1,56,56,56).T(0,1,3,2).resh(D.m.shape[0],-1).scale(7.0); return I(t.m/672,(t.r/672+U*abs(t.m))*INF)
DY=[dl(Y,c) for c in chunks]; DQ=[dl(q,c) for c in chunks]; gfull=max(ein('ix,x->i',d,q.resh(-1)).scale(2.0).norm() for d in DY); say('full gradient (70 directions) norm <=',gfull)
for i,c in enumerate(chunks):
    qd=Qn(DY[i])
    for j,d in enumerate(chunks):
        t=ein('ix,jx->ij',qd,DY[j]).scale(2.0)+ein('ix,jx->ij',DQ[i],DY[j])+ein('ix,jx->ij',DY[i],DQ[j]); H[np.ix_(c,d)]=t.m; Hr[np.ix_(c,d)]=t.r
del DY,DQ
def mulL(t,c): t=t.scale(c); m=t.m*L2.m; return I(m,(t.r*(abs(L2.m)+L2.r)+abs(t.m)*L2.r+U*abs(m)+1e-300)*INF)
P0=ein('acd,icd->ai',Y,B); PP0=ein('ai,aj->ij',P0,P0); w0=float(F(J['w'])); M0=mulL(I(H,Hr),a0)+mulL(PP0,w0); Sr=I(Si.m[:,rot],Si.r[:,rot]); G=mulL(ein('cm,cn->mn',Sr,Sr),b0)
PP=ein('iab,jbc->ijac',B,B)
Nn=ein('mab,ijab->mij',ein('cm,cab->mab',Sr,Y).scale(-4.0)+ein('cm,abc->mab',Sr,Y).scale(24.0),PP)+ein('iam,aj->mij',ein('iab,bm->iam',B,Sr),P0).scale(q0); Nn=mulL((Nn-Nn.T(0,2,1)).scale(.5),1.0)
# distance between the exact critical point and the stored point: |phi| <= rho in Frobenius norm of e7 elements
e6=np.expm1(6*rho)*1.01; e4=np.expm1(4*rho)*1.01; e2=np.expm1(2*rho)*1.01; Lm=abs(L2.m)+L2.r; dV=8/672*Yn**2*e6; dL=Lm*dV/(abs(V.m)-V.r-dV); s2=Si.norm()**2
errM0=M0.r.sum(1).max()+(abs(a0)*36*8/672+w0)*Yn**2*(e6*(Lm+dL)+dL)+1e-15*Yn**2   # w0 = 1/6 is rounded
errG=G.r.sum(1).max()+abs(b0)*s2*(e2*(Lm+dL)+dL)
errN=Nn.r.sum(2).max()+40*Si.norm()*Yn*(e4*(Lm+dL)+dL)
say('L^2 =',L2.m,'operator norm errors: M0 %.1e G %.1e N %.1e'%(errM0,errG,errN)); m0e=np.linalg.eigvalsh(M0.m); say('level 0, first term of (6):',np.round(m0e[:4],5),'...',np.round(m0e[-3:],5))
M0m=(M0.m+M0.m.T)/2; Gm=(G.m+G.m.T)/2; Nm=(Nn.m-Nn.m.transpose(0,2,1))/2   # symmetrising moves each matrix by at most the same errors again
errM0*=2; errG*=2; errN*=2; ok=True
# ---- all levels l >= NN+1: the lemma
pidx={p:i for i,p in enumerate(rotp)}; F4=[]
for qd in itertools.combinations(range(7),4):
    w4=np.zeros((21,21)); a,b,c_,d_=qd
    for p1,p2,sg in (((a,b),(c_,d_),1),((a,c_),(b,d_),-1),((a,d_),(b,c_),1)): w4[pidx[p1],pidx[p2]]=w4[pidx[p2],pidx[p1]]=sg
    F4.append(w4)
def lemma_params(l):
    pr=-sum(np.sum(x*Gm)/6*x for x in F4); best=(-9,)
    for t in np.linspace(0,1.2,13):
        gg=Gm+t*pr; mu=np.linalg.eigvalsh(gg)[0]
        for s in mu*np.linspace(.02,.98,49):
            if mu>0:
                e=np.linalg.eigvalsh(M0m+(2.25+s*l*(l+5))*np.eye(70)+np.einsum('iab,ij,jbc->ac',Nm,np.linalg.inv(gg-s*np.eye(21)),Nm,optimize=True)/4)[0]
                if e>best[0]: best=(e,t,s)
    return best
bp=lemma_params(NN+1); say('lemma at l0 =',NN+1,'margin of the Schur complement',bp)
if bp[0]>0:
    co=[-bp[1]*float(np.sum(x*Gm)/6) for x in F4]; w4=sum(c*x for c,x in zip(co,F4)); s=bp[2]; cM=2.25+s*(NN+1)*(NN+6)
    Qm=np.zeros((1540,1540)); Qm[:70,:70]=M0m+cM*np.eye(70); Qm[70:,70:]=np.kron(Gm+w4-s*np.eye(21),np.eye(70))
    for j in range(21): Qm[:70,70+70*j:140+70*j]=Nm[j]/2; Qm[70+70*j:140+70*j,:70]=Nm[j].T/2
    # the 4-form coefficients and s are doubles taken as exact; rounding in assembling Qm below 1e-12 per row entry
    err=errM0+errG+21*errN+1e-9; say('lowest eigenvalue of Q (numerical)',np.linalg.eigvalsh(Qm)[0])
    for sh in (1e-3,1e-4,1e-5):
        r=psd(Qm.copy(),err,sh)
        if r[0]: break
    say('LEMMA l >=',NN+1,'certified' if r[0] else 'FAILED','(error bound %.1e < shift %.0e)'%(r[1],sh)); ok&=r[0]
else: ok=False; say('LEMMA fails at this l0')
# ---- levels 0..NN: oscillator spaces P_NN and P_(NN-1)
def fock(n):
    st=[tuple(c.count(i) for i in range(7)) for c in itertools.combinations_with_replacement(range(7),n)]; id={s:k for k,s in enumerate(st)}; T=[]
    for (a,b) in rotp:
        r=[];c=[];v=[]
        for s,k in id.items():
            for (p,q_,sg) in ((a,b,1),(b,a,-1)):
                if s[q_]: t=list(s); t[q_]-=1; t[p]+=1; r.append(id[tuple(t)]); c.append(k); v.append(J['sgn']*sg*np.sqrt(s[q_]*(s[p]+1)))
        T.append(sp.csr_matrix((v,(r,c)),shape=(len(st),len(st))))
    return st,T
s7=np.array([[1,1,1,-1,-1,-1,-1],[1,-1,-1,1,1,-1,-1],[1,-1,1,-1,1,-1,1]])
if 70*comb(NN+6,6)/2**len(use)>31000: sys.exit('cert: blocks too large for this machine, dimension %d'%(70*comb(NN+6,6)/2**len(use)))
for n_ in ([NN,NN-1] if NN>0 else [0]):
    st,T=fock(n_); D=len(st); assert D==comb(n_+6,6); M2=sp.csr_matrix((D,D)); Ma=sp.csr_matrix((D,D))
    for i in range(21):
        M2=M2-T[i]@sum(Gm[i,j]*T[j] for j in range(21)); Ma=Ma+abs(T[i])@sum(abs(Gm[i,j])*abs(T[j]) for j in range(21))
    M2=(M2+M2.T)/2; err=errM0+errG*21*n_*n_+errN*21*n_+600*U*float(Ma.sum(1).max())+100*U*(70*abs(M0m).max()+n_*float(abs(Nm).sum((0,2)).max())+10)
    ss=np.array([[np.prod(s7[k]**np.array(s)) for s in st] for k in use]); kf=((ss<0)*np.array([1,2,4][:len(use)])[:,None]).sum(0); kv=((SG[:,use]<0)*np.array([1,2,4][:len(use)])).sum(1)
    for block in range(2**len(use)):
        sets=[np.where(kf==(block^int(kv[i])))[0] for i in range(70)]; off=np.cumsum([0]+[len(x) for x in sets]); A=np.zeros((off[-1],off[-1])); 
        cls={c:np.where(kf==c)[0] for c in range(2**len(use))}; Tc={}
        for c in cls: Tc[c]=M2[cls[c]][:,cls[c]].toarray()
        TT={}
        for i in range(21):
            for c in cls:
                for d in cls:
                    t=T[i][cls[c]][:,cls[d]]
                    if t.nnz: TT[(i,c,d)]=t.tocoo()
        for x in range(70):
            cx=block^int(kv[x]); 
            for y in range(70):
                cy=block^int(kv[y]); bl=A[off[x]:off[x+1],off[y]:off[y+1]]
                if cx==cy and M0m[x,y]: bl[np.arange(len(cls[cx])),np.arange(len(cls[cx]))]+=M0m[x,y]
                if x==y: bl+=Tc[cx]
                for i in range(21):
                    if Nm[i,x,y] and (i,cx,cy) in TT: t=TT[(i,cx,cy)]; bl[t.row,t.col]+=Nm[i,x,y]*t.data
        low=''; dim=A.shape[0]
        if '--eig' in sys.argv and dim<17000: import scipy.sparse.linalg as sla; low='lowest eigenvalue of A L^2 (numerical): %.5f'%(sla.eigsh(A,k=1,which='SA',return_eigenvectors=False,tol=1e-6)[0])
        A[np.diag_indices(dim)]+=2.25; r=psd(A,err,CSH); ok&=r[0]
        say('P_%d block %d dimension %d'%(n_,block,dim),'POSITIVE' if r[0] else 'NOT CERTIFIED','(error bound %.1e < shift %.0e)'%(r[1],CSH),low); del A
print('RESULT','%.7f'%V.m,KEY,'all levels stable: A L^2 > -9/4 at every level (0..%d by Cholesky, >= %d by the lemma)'%(NN,NN+1) if ok else 'not certified',flush=True)
