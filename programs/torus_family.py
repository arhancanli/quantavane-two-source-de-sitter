"""Floating point: the solutions with O4-planes along e4 and D6-branes near the point of Section 4, inside the structure of Proposition 8 (Lam=1).
Frame: [X,e5]=al<e1,X>e4, [e4,e5]=nu e1+c e2; e2,e3,e6 central; the D6-branes are transverse to e4, e5 and n=(n1 e1+n2 e2+n6 e6)/|n|, T=-t6.
Continuation: directed walks (to the smallest t4, |t6|, kappa and to large t4, T) and random walks.  At the sampled points:
all residuals, the dimension of the solution set, kappa=t4/(om|C|) with |C|^2=H136^2+H236^2, and the smallest mass^2/V of the 33 scalars that enter V.
This program samples the first two of the three surfaces of solutions that we know (Section 13); a point of the second one is in torus_branch2.txt (found by random starts with torus_search_restricted.py)."""
import numpy as np
from itertools import combinations
import torus_search_restricted as R
o={1:0,5:1,2:2,6:3,3:4}; inv={v:k for k,v in o.items()}; C3=list(combinations(range(5),3)); C2=list(combinations(range(5),2))
sg=lambda t: (-1)**sum(t[i]>t[j] for i in range(len(t)) for j in range(i+1,len(t)))
def unit(i,s=1.): v=np.zeros(50); v[i]=s; return v
names=['al','nu','c','m','n6','n1','n2']; cols=[unit(0),unit(2),unit(7),unit(41),unit(48),unit(45),unit(47)]
for off,pre,Ls in((10,'H',C3),(30,'F',C2),(20,'W',C3)):             # W_abc = F4_{4abc}
    for q,t in enumerate(Ls):
        k=[inv[a] for a in t]; nm=pre+''.join(map(str,sorted(k)))
        if nm in('H123','H126'): continue                         # excluded by dH=0
        names.append(nm); cols.append(unit(off+q,sg(k)))
Lm=np.array(cols); NV=len(names); ix={a:i for i,a in enumerate(names)}; n1=NV+1; I=np.eye(n1)
g=lambda z: np.concatenate([np.atleast_1d(v) for v in R.groups(z[:NV]@Lm,z[NV]).values()])
d=[g(I[i]) for i in range(n1)]; M=len(d[0]); Q=np.zeros((n1,n1,M))
for i in range(n1):
    Q[i,i]=d[i]
    for j in range(i): Q[i,j]=Q[j,i]=(g(I[i]+I[j])-d[i]-d[j])/2
Q=Q[:,:,np.abs(Q).reshape(-1,M).max(0)>1e-12]; M=Q.shape[2]; Q2=Q.reshape(n1,-1)
def rj(z): J=2*(z@Q2).reshape(n1,M); return z@J/2,J[:NV].T
def newton(z):
    for _ in range(9):
        r,J=rj(z); dz=np.linalg.lstsq(J,-r,rcond=1e-8)[0]; z=z.copy(); z[:NV]+=dz
        if np.abs(dz).max()<1e-13*np.abs(z).max(): break
    return z,np.abs(rj(z)[0]).max()
def tangent(z): U,s,Vt=np.linalg.svd(rj(z)[1]); return Vt[-2:],s
def inva(z):
    v=dict(zip(names,z)); al,N,H,Om,F,_,_=R.unpack(z[:NV]@Lm); G=np.einsum('abcde,de->abc',R.eps,F)/2
    return dict(t4=al*Om[2,3,4]+(H*G).sum()/6,T=v['m']**2,kappa=(al*Om[2,3,4]+(H*G).sum()/6)/np.sqrt(-v['al']*v['nu']*(v['H136']**2+v['H236']**2)),tilt=np.hypot(v['n1'],v['n2'])/abs(v['m']))
# --- mass matrix -----------------------------------------------------------------------------------------------------------------------------
A15=[(i,j) for i in range(5) for j in range(i,5)]; NF=33; K=np.array([.25]+[.25 if i==j else .5 for i,j in A15]+[2.]+[.5]*16)
def cyc(X): return X+X.transpose(0,2,3,1)+X.transpose(0,3,1,2)
def tri(v):
    T=np.zeros(v.shape[:-1]+(5,5,5))
    for q,(i,j,k) in enumerate(C3):
        for (a,b,c),s in(((i,j,k),1),((j,k,i),1),((k,i,j),1),((j,i,k),-1),((i,k,j),-1),((k,j,i),-1)): T[...,a,b,c]=s*v[...,q]
    return T
def pots(z,Y):                                                    # potential for the displacements Y: g44, g_ab (15), dilaton, B_4a, C_4, C_abc
    al,N,H,Om,F,u1,u2=R.unpack(z[:NV]@Lm); n=len(Y); T=u1@u1; G=np.einsum('abcde,de->abc',R.eps,F)/2; t4=al*Om[2,3,4]+(H*G).sum()/6; A=np.zeros((5,5)); A[0,1]=al; A[1,0]=-al; h=np.zeros((n,5,5))
    for q,(i,j) in enumerate(A15): h[:,i,j]=h[:,j,i]=Y[:,1+q]
    be=Y[:,17:22]; chi=Y[:,22,None,None]; C=tri(Y[:,23:]); k=h/2; k2=k@k; k3=k2@k; E=np.eye(5)+k+k2/2+k3/6+k2@k2/24+k2@k3/120; Mi=np.eye(5)-k+k2/2-k3/6+k2@k2/24-k2@k3/120
    e4=np.exp(Y[:,0]/2); l=Y[:,0]/2+np.trace(h,axis1=1,axis2=2)/2; sq=np.exp(l); phi=Y[:,16]+l/2; p2=lambda X: Mi.transpose(0,2,1)@X@Mi; p3=lambda X: np.einsum('nabc,nai,nbj,nck->nijk',X,Mi,Mi,Mi,optimize=True)
    w=lambda b,F: cyc(np.einsum('na,nbc->nabc',b,F)); An=p2(A[None])*e4[:,None,None]; Nn=E@N@Mi/e4[:,None,None]
    Rs=-.25*(An**2).sum((1,2))-.5*(Nn**2).sum((1,2))-.5*np.einsum('nab,nba->n',Nn,Nn)-(An*Nn).sum((1,2)); F2=F[None]-chi*A
    O=Om[None]-cyc(np.einsum('xa,nxbc->nabc',N,C))+chi[...,None]*H+w(be,F2); H1=H[None]-w(be,np.broadcast_to(A,(n,5,5)))
    flux=(p2(F2)**2).sum((1,2))/2+(p3(O)**2).sum((1,2,3))/6/e4**2; X=np.einsum('ka,nai->nki',np.stack([u1,u2])/np.sqrt(T),Mi); g2=X@X.transpose(0,2,1); v6=sq/e4*np.sqrt(np.linalg.det(g2))
    return .5*(np.exp(2*phi)/sq)**2*(np.exp(-2*phi)*sq*(-Rs+(p3(H1)**2).sum((1,2,3))/12)+.5*sq*flux-np.exp(-phi)*(t4*e4-T*v6))
iu=[(i,j) for i in range(NF) for j in range(i,NF)]; J=np.eye(NF); pp=np.array([J[i]+J[j] for i,j in iu]); pm=np.array([J[i]-J[j] for i,j in iu]); W=1/np.sqrt(K)
def masses(z):
    def Hs(h): a=pots(z,np.vstack([h*pp,-h*pp,h*pm,-h*pm])).reshape(4,-1); return (a[0]+a[1]-a[2]-a[3])/(4*h*h)
    v=(4*Hs(5e-4)-Hs(1e-3))/3; X=np.zeros((NF,NF))
    for (i,j),q in zip(iu,v): X[i,j]=X[j,i]=q
    return np.linalg.eigvalsh(W[:,None]*X*W),pots(z,np.zeros((1,NF)))[0]
# --- walks -----------------------------------------------------------------------------------------------------------------------------------
def start():
    P={l.split('=')[0].strip():float(l.split('=')[1]) for l in open('torus_point60.txt')}; nu,c,k,q,w=(P[a] for a in('nu','c','k','q','w')); z=np.zeros(n1); z[-1]=1; s=np.sqrt(P['T'])
    v={'al':P['al'],'nu':nu,'c':c,'m':s,'n6':s,'H136':-c*k,'H236':nu*k,'F13':-c*q,'F23':nu*q}; v.update({a:b for a,b in P.items() if a[0]=='H' or(a[0]=='F' and len(a)==3)})
    F4={'1345':nu*w,'2345':c*w}; F4.update({a[1:]:b for a,b in P.items() if a[0]=='F' and len(a)==5}); v.update({'W'+a.replace('4',''):(-1)**a.index('4')*b for a,b in F4.items()})
    for a,b in v.items(): z[ix[a]]=b
    return z
def climb(z,f,steps,end=3e3):                                      # maximise f along the solution set
    st=.02; path=[z]
    for _ in range(steps):
        T,_s=tangent(z); n=np.linalg.norm(z); G=np.array([(f(z+np.append(1e-5*n*t,0))-f(z-np.append(1e-5*n*t,0)))/2e-5 for t in T]); a=np.linalg.norm(G)
        if a<1e-7 or n>end: break
        for _i in range(25):
            y,r=newton(z+np.append(st*n*(G/a@T),0))
            if r<1e-10*n*n and np.linalg.norm(y-z)<3*st*n and f(y)>f(z): break
            st/=2
        else: break
        z=y; st=min(1.6*st,.3); path.append(z)
    return path
def second():
    z=np.zeros(n1); z[-1]=1
    for l in open('torus_branch2.txt'): a,b=l.split('='); z[ix[a.strip()]]=float(b)
    return newton(z)[0]
def dim(z): s=tangent(z)[1]; return NV-int((s>1e-10*s[0]).sum())
def sample(p,seed):
    L=lambda k,s: (lambda z: s*np.log(inva(z)[k])); S=[]
    for nm,f in(('smallest t4',L('t4',-1)),('smallest |t6|',L('T',-1)),('smallest kappa',L('kappa',-1)),('largest |t6|',L('T',1)),('largest t4',L('t4',1)),('largest tilt',lambda z:inva(z)['tilt'])):
        w=climb(p,f,150); S+=w; print('  walk to the',nm.ljust(14),{a:float('%.7g'%b) for a,b in inva(w[-1]).items()})
    rng=np.random.default_rng(seed); pool=S[:]; S=S[::6]
    for walk in range(60):
        z=pool[rng.integers(len(pool))]; T,_s=tangent(z); th=rng.uniform(0,2*np.pi); v=np.cos(th)*T[0]+np.sin(th)*T[1]
        for k in range(24):
            T,_s=tangent(z); v=(T@v)@T; v/=np.linalg.norm(v); n=np.linalg.norm(z); y,r=newton(z+np.append(.12*n*v,0))
            if r>1e-10*n*n or np.linalg.norm(y-z)>.4*n or n>1500: break
            v=(y-z)[:NV]; z=y
            if k%4==3: S.append(z); pool.append(z)
    I_=[inva(z) for z in S]; W0=[masses(z) for z in S]; m=np.array([w[0] for w,_ in W0]); V=np.array([v for _,v in W0]); res=max(np.abs(rj(z)[0]).max()/i['t4'] for z,i in zip(S,I_)); ds={dim(z) for z,i in zip(S,I_) if i['t4']<2e4}
    mn=lambda k: min(i[k] for i in I_); c2=[(z[ix['H136']]**2+z[ix['H236']]**2)/i['t4'] for z,i in zip(S,I_)]
    print('  points %d, residual/t4 below %.0e, |V-1| below %.0e, dimension of the solution set %s'%(len(S),res,np.abs(V-1).max(),ds)); print('  t4 from %.4f to %.3g, |t6| from %.4f to %.3g, kappa from %.4f, |C|^2/t4 from %.3f to %.3f, tilt up to %.3f, smallest mass^2/V from %.4g to %.4f'%(mn('t4'),max(i['t4'] for i in I_),mn('T'),max(i['T'] for i in I_),mn('kappa'),min(c2),max(c2),max(i['tilt'] for i in I_),m.min(),m.max()))
    return len(S),mn('t4'),mn('T'),mn('kappa'),m.max(),ds=={2},min(c2),max(c2)
if __name__=='__main__':
    p=start(); print('certified point: residual %.0e, dimension of the solution set %d, smallest mass^2/V %.4f'%(np.abs(rj(p)[0]).max(),dim(p),masses(p)[0][0])); print('surface through the certified point'); a=sample(p,4); print('second surface'); b=sample(second(),5)
    print('RESULT points',a[0]+b[0],'| smallest mass^2/V below -2.7 on all: %s | first surface t4 >= 366.70, |t6| >= 25.23, kappa > 7.36: %s | second surface t4 >= 887.6, kappa > 2.52: %s | dimension 2: %s'%(max(a[4],b[4])<-2.7,a[1]>=366.70 and a[2]>=25.23 and a[3]>7.36,b[1]>=887.6 and b[3]>2.52,a[5] and b[5]))
