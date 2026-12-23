"""NUMERICAL search, numpy only. Three inequalities about 3x3 matrices; every quantity called ratio must stay below 1.
usage: python search.py [seconds per job, default 600] [processes, default 4] [seeds, default 4] [names of jobs, default all]
jobs: neg = case X<0; pos0, pos1 = case X>0 with all weights positive / one weight negative; cert = the matrix bound U in five letters for X<0.
controls (must exceed 1): neg_c (without the constant term and without the bound on f), pos0_c, pos1_c (without the constant term).
Every job prints START and RESULT; then one SUMMARY line per job and a last line LAST ... ALL=True or ALL=False. Exit code 0 if and only if all jobs
stay below 1 and all controls exceed 1. A numerical search proves nothing. Points where an eigenvalue routine does not converge or a number is not finite are
left out and counted (skipped)."""
import numpy as np,sys,time,itertools
from multiprocessing import Pool
np.seterr(all='ignore'); J=[(1,2),(2,0),(0,1)]; ix={}
for m_,(j_,k_) in enumerate(J): ix[m_,j_]=2*m_; ix[m_,k_]=2*m_+1
TH2=[0.,.5,1.]; RL=[0,.15,.3,.45,.55,.6,.667,.7,.75,.8,.85,.9,.93,.96,.98,.99,.995,.9995,1.]; SKIP=[0]     # values of rho in units of max(1,e); REG=0; CON=1
def fmax(be):
    be=np.atleast_1d(np.asarray(be,float)); y=np.linspace(1e-5,.12,4000)[:,None]; f2=np.zeros_like(be)
    for _ in range(60): f2=.5*f2+.5*np.maximum(0,(20*y-100*y*y-6*y*(1+be+f2)/(1-4*y)).max(0))
    return np.minimum(np.sqrt(f2),be/3**.5)
BG=np.linspace(.01,2.33,120); FG=fmax(BG)
def ev(x,LT=1,fmode=1):
    kap=1.
    y=np.exp(np.clip(x[:3],-6,6)); r=1/(1+np.exp(-np.clip(x[3],-6,9))); ga=np.stack([1+np.exp(-3*x[0]),0*x[0],0*x[0]]) if 0 else y.sum(0)/(y*r); K=ga.shape[1]
    P=np.zeros((3,3,K))-1
    for i in range(3): P[i,i]=ga[i]-1
    N=x[4:13].reshape(3,3,-1); b=np.einsum('ijn,jkn->ikn',N,P); be0=(b*N).sum((0,1)); be=7/3/(1+np.exp(-x[13])); N=N*np.sqrt(be/be0); b=b*np.sqrt(be/be0); fm=np.interp(be,BG,FG) if fmode else 1e6
    A=0
    for i,(j,k) in enumerate(J): A=A+ga[i]*(P[j,j]*N[i,j]**2+P[k,k]*N[i,k]**2-2*N[i,j]*N[i,k]+P[i,i]*(N[j,i]**2+N[k,i]**2))
    z=[ga[1]*ga[2]-ga[1]-ga[2],ga[2]*ga[0]-ga[2]-ga[0],ga[0]*ga[1]-ga[0]-ga[1]]
    c=lambda a,e:b[(a+1)%3,(e+1)%3]*b[(a+2)%3,(e+2)%3]-b[(a+1)%3,(e+2)%3]*b[(a+2)%3,(e+1)%3]
    row=[]; sL=(1/ga).sum(0) 
    for a in range(3):
        k,i=J[a]
        Wk=ga[i]*b[k,i]*b[i,a]-kap*c(a,k); Wi=ga[k]*b[i,k]*b[k,a]-kap*c(a,i); s1,s2=Wk,-Wi; h=2*(kap-1)+(2*sL/(1-sL)*(1+be)/(7-3*be) if LT else 0)
        F11=z[k];F22=z[i];F12=-ga[a]
        row.append((s1,s2,F11,F22,F12,ga[a]**2*(ga[i]-1)+(ga[k]+1)*z[k]+h*F11,ga[a]**2*(ga[k]-1)+(ga[i]+1)*z[i]+h*F22,-(ga[a]**2+ga[a])+h*F12))
    def at(mu):
        v=0;f2=0
        for s1,s2,F11,F22,F12,B11,B22,B12 in row:
            b1=B11+mu*F11;b2=B22+mu*F22;b3=B12+mu*F12; dt=b1*b2-b3**2; y1=(b2*s1-b3*s2)/dt; y2=(b1*s2-b3*s1)/dt; v=v-(s1*y1+s2*y2); f2=f2+F11*y1**2+F22*y2**2+2*F12*y1*y2
        return v-mu*fm**2,f2
    lo=np.full(K,-12.);hi=np.full(K,30.)
    for _ in range(20):
        md=.5*(lo+hi); f2=at(np.exp(md))[1]; up=f2>fm**2; lo=np.where(up,md,lo); hi=np.where(up,hi,md)
    val=np.stack([at(0*fm)[0],at(np.exp(hi))[0],at(np.exp(lo))[0]])
    m=val.max(0); rho=-m/A; rho=np.where(np.isfinite(rho),rho,-9)
    return rho
def mats(a,be,LT=1,Lr=None):
    K=a.shape[1]; pi=a.prod(0); E=(a**2).sum(0)+2*pi; z=np.zeros((K,6,6)); A=z.copy(); P=np.zeros((K,3,3))
    g_=[a[(i+1)%3]*a[(i+2)%3]/(a[i]+a[(i+1)%3]*a[(i+2)%3]) for i in range(3)]; s=sum(g_); l=2*pi*s/(1-s)*(1+be)/(7-3*be)*LT if Lr is None else 4*pi*s/(1-s)*Lr
    for m,(j,k) in enumerate(J):
        P[:,m,m]=1; P[:,j,k]=P[:,k,j]=-a[m]; u,v=ix[m,j],ix[m,k]; A[:,u,u]=a[m]**2+a[j]**2+2*pi; A[:,v,v]=a[m]**2+a[k]**2+2*pi; A[:,u,v]=A[:,v,u]=-(a[m]**2+pi)*a[m]
    # Y entries e=(row r, col c); B',F blocks
    Bi=np.zeros((K,6,6)); Fi=Bi.copy()
    for r,(k,i) in enumerate(J):   # columns k,i with third index: Y_ri third=k ; Y_rk third=i
        F11=1-a[k]**2; F22=1-a[i]**2; F12=-(a[r]+a[i]*a[k])
        B11=a[r]**2+2*pi+a[i]**2*a[k]**2+(a[k]**2+2*pi)*(1-a[k]**2)+l*F11; B22=a[r]**2+2*pi+a[i]**2*a[k]**2+(a[i]**2+2*pi)*(1-a[i]**2)+l*F22; B12=-(a[r]**2+pi)*(a[r]+2*a[i]*a[k])+l*F12
        e1,e2=ix[r,i],ix[r,k]
        for M,x,y,w in ((Bi,B11,B22,B12),(Fi,F11,F22,F12)): d=x*y-w*w; M[:,e1,e1]=y/d; M[:,e2,e2]=x/d; M[:,e1,e2]=M[:,e2,e1]=-w/d
    return A,P,Bi,Fi,pi
def forms(a,th,pi):
    K=a.shape[1]; Kb=np.zeros((K,6,9,6)); Kn=np.zeros((K,6,6,6))
    for i in range(3):
        for sg,(j,k) in ((1,J[i]),(-1,J[i][::-1])):
            e=ix[j,i]; nu_i=np.zeros((K,6)); nu_i[:,ix[i,j]]=1-a[k]**2; nu_i[:,ix[i,k]]=-(a[i]+a[j]*a[k]); nk=np.zeros((K,6)); nk[:,ix[k,i]]=1-a[j]**2; nk[:,ix[k,j]]=-(a[k]+a[i]*a[j])
            mu=np.zeros((K,6)); mu[:,ix[k,i]]=a[i]+a[j]*a[k]; mu[:,ix[k,j]]=-(a[j]+a[i]*a[k]); t=th[i]
            Kb[:,e,3*k+i]+=sg*(t*a[i]**2)[:,None]*nu_i; Kb[:,e,3*k+k]-=sg*((1-t)*a[i]**2*a[j])[:,None]*nu_i; Kb[:,e,3*i+i]-=sg*(a[i]*a[k])[:,None]*mu
            q=sg*((1-t)*a[i]**2)[:,None,None]*nk[:,:,None]*nu_i[:,None,:]; Kn[:,e]+=.5*(q+q.transpose(0,2,1))
    return Kb,Kn
def dec(x):
    d=np.exp(x[:3]); 
    # scale so that sum a^2+2pi = E in (0,1): bisection
    E=1/(1+np.exp(-x[3])); lo=np.zeros(x.shape[1]); hi=1/np.sqrt((d**2).sum(0))
    for _ in range(40): t=.5*(lo+hi); up=t**2*(d**2).sum(0)+2*t**3*d.prod(0)>E; hi=np.where(up,t,hi); lo=np.where(up,lo,t)
    return lo*d,7/3/(1+np.exp(-x[4]))
def Lmin(be,f):
    T=1+be+f*f; y=0*be
    for _ in range(25): y=y-(20*y-6*y*T/(1-4*y)-100*y*y-f*f)/(20-6*T/(1-4*y)**2-200*y)
    return y*T/(1-4*y)
def U(a,be,fm,taus=(1.,1.6)):
    A,P,Bi,Fi,pi=mats(a,be,1,Lmin(be,fm)/fm**2); K=a.shape[1]; A=np.where(np.isfinite(A).all((1,2))[:,None,None],A,np.eye(6)); w,V=np.linalg.eigh(A); Ah=np.einsum('nij,nj,nkj->nik',V,w**-.5,V); PP=np.zeros((K,9,9)); Dt=1-(a**2).sum(0)-2*pi
    for m in range(3): PP[:,3*m:3*m+3,3*m:3*m+3]=P
    best=np.full(K,1e9); bt=np.zeros(K,int); one=np.ones(K); TT=list(itertools.product(TH2,repeat=3)); S1=[]; S2=[]
    for i,(j,k) in enumerate(J):
        S=np.zeros((K,6,6)); u,v=ix[i,j],ix[i,k]; r=np.sqrt((1-a[i]**2)/Dt)
        S[:,u,u]+=r*(1-a[k]**2); S[:,v,v]+=r*(1-a[j]**2); S[:,u,v]-=r*(a[i]+a[j]*a[k]); S[:,v,u]=S[:,u,v]
        Sa=S.copy()
        for (j_,k_) in ((j,k),(k,j)):
            nk=np.zeros((K,6)); nk[:,ix[k_,i]]=1-a[j_]**2; nk[:,ix[k_,j_]]=-(a[k_]+a[i]*a[j_]); S+=(r*(1-a[k_]**2))[:,None,None]*nk[:,:,None]*nk[:,None,:]
        S1.append(Sa*(a[i]**2)[:,None,None]); S2.append((S-Sa)*(a[i]**2)[:,None,None])
    for q,th in enumerate(TT):
        Kb,_=forms(a,[one*t for t in th],pi); X=np.einsum('nepi,nij->nepj',Kb,Ah); X2=np.einsum('npq,neqj->nepj',PP,X); X3=np.einsum('nef,nfpj->nepj',Bi,X2); Mb=np.einsum('nepi,nepj->nij',X,X3)
        for ta in taus:
            S=sum((1-th[i])*(ta*S1[i]+S2[i]/ta) for i in range(3)); u=np.linalg.eigvalsh(be[:,None,None]*Mb+fm[:,None,None]*np.einsum('nij,njk,nkl->nil',Ah,S,Ah))[:,-1]; up=u<best; best=np.where(up,u,best); bt=np.where(up,q,bt)
    return best,bt,TT
def low(M):   # smallest eigenvalue per matrix; -1 (not allowed) where the matrix is not finite or the routine does not converge
    bad=~np.isfinite(M).all((1,2)); M=np.where(bad[:,None,None],-np.eye(M.shape[1]),M); SKIP[0]+=int(bad.sum())
    try: return np.linalg.eigvalsh(M)[:,0]
    except np.linalg.LinAlgError:
        v=np.full(len(M),-1.)
        for q,m in enumerate(M):
            try: v[q]=np.linalg.eigvalsh(m)[0]
            except np.linalg.LinAlgError: SKIP[0]+=1
        return v
def geo(x):
    # P = u u^T + diag(e) with u=1, e_i=c_i ; a_k=1/sqrt((1+c_i)(1+c_j))
    c=np.exp(np.clip(x[:3],-8,8)); 
    if REG: c=c.copy(); r=1/(1+np.exp(-x[3])); c[0]=-r/(1+1/c[1]+1/c[2])   # e2(c)+e3(c)>0 <=> -1/c0 > 1+1/c1+1/c2
    p=1+c; a=np.stack([1/np.sqrt(p[j]*p[k]) for j,k in J]); return c,a
def c1(x,RHO=0):
    c,a=geo(x); K=x.shape[1]; d=np.exp(np.clip(x[4:7],-6,6)); d[2]=1; P=np.zeros((K,3,3))
    for i,(j,k) in enumerate(J): P[:,i,i]=d[i]**2; P[:,j,k]=P[:,k,j]=a[i]*d[j]*d[k]
    Z=np.zeros((K,3,3))
    for i in range(3):
        for j in range(3): i1,i2,j1,j2=(i+1)%3,(i+2)%3,(j+1)%3,(j+2)%3; Z[:,i,j]=P[:,i1,j1]*P[:,i2,j2]-P[:,i1,j2]*P[:,i2,j1]
    D=(P[:,0]*Z[:,0]).sum(1); X=P[:,0,1]*P[:,1,2]*P[:,2,0]; om=[-P[:,j,k]*Z[:,j,k] for j,k in J]; e2=om[0]*om[1]+om[1]*om[2]+om[2]*om[0]
    Kf=np.zeros((K,3,3)); Cf=np.zeros((K,3,3)); 
    for i,(j,k) in enumerate(J):
        th=np.zeros((3,3)); th[j,j]=th[k,k]=1; th[j,k]=th[k,j]=-3
        Kf+=th*(Z[:,i,i]/(2*D))[:,None,None]; Cf-=th*(P[:,j,k]**2*(om[j]+om[k])/D)[:,None,None]
    dg=np.stack([P[:,i,i] for i in range(3)],1); Kf+=dg[:,:,None]*dg[:,None,:]/(2*D)[:,None,None]; S=Cf+Kf*(4*e2/D)[:,None,None]; C=S-2*X[:,None,None]*Kf
    if RHO==2:
        sc=np.sqrt(np.einsum('nii->ni',np.abs(S)+2*X[:,None,None]*np.abs(Kf))+1e-300); nn=sc[:,:,None]*sc[:,None,:]; e_=e2/(X*D); un=np.maximum(1,np.where(np.isfinite(e_),e_,1)); return [low((S-2*(r*un*X)[:,None,None]*Kf)/nn)>-1e-11 for r in RL],e_
    if RHO: w_,V=np.linalg.eigh(S); w_=np.maximum(w_,1e-13*w_[:,-1:]); H=np.einsum('nij,nj,nkj->nik',V,w_**-.5,V); lm=np.linalg.eigvalsh(H@(2*X[:,None,None]*Kf)@H)[:,-1]; return np.minimum(1,1/np.maximum(lm,1e-9)),e2/(X*D)
    s=np.sqrt(np.einsum('nii->ni',np.abs(S))+1e-300); C=C/s[:,:,None]/s[:,None,:]; S=S/s[:,:,None]/s[:,None,:]
    return -np.linalg.eigvalsh(C)[:,0]
def c2(x):
    c,a=geo(x); K=x.shape[1]; pi=a.prod(0); om=[a[i]**2-pi for i in range(3)]; P=np.zeros((3,3,K))
    for i,(j,k) in enumerate(J): P[i,i]=1; P[j,k]=P[k,j]=a[i]
    N=x[7:16].reshape(3,3,-1); b=np.einsum('ijn,jkn->ikn',N,P); be=7/3/(1+np.exp(-x[16])); q=np.sqrt(be/(b*N).sum((0,1))); N=N*q;b=b*q; fm=np.interp(be,BG,FG); A=0; y=[]
    for i,(j,k) in enumerate(J): A=A+om[i]*(N[i,j]**2+N[i,k]**2+2*a[i]*N[i,j]*N[i,k]+N[j,i]**2+N[k,i]**2)
    cof=lambda a_,e:b[(a_+1)%3,(e+1)%3]*b[(a_+2)%3,(e+2)%3]-b[(a_+1)%3,(e+2)%3]*b[(a_+2)%3,(e+1)%3]
    for r,(k,i) in enumerate(J):   # row r; Y_ri (w_i, third k), Y_rk (w_k, third i); (i,r,k) cyclic
        s1=om[i]*b[k,i]*b[i,r]+pi*cof(r,k); s2=-(om[k]*b[i,k]*b[k,r]+pi*cof(r,i)); F=(1-a[k]**2,1-a[i]**2,-(a[i]*a[k]-a[r]))
        # Sum om R_F : Y_ri^2 [om_r + om_k(1-a_k^2)+om_i a_k^2], cross 2 om_r a_r Y_ri Y_rk (P_ii P_jk w_j w_k q_i^2 *2)
        y.append((s1,s2,*F,om[r]+om[k]*F[0]+om[i]*a[k]**2,om[r]+om[i]*F[1]+om[k]*a[i]**2,om[r]*a[r]))
    ok,eD=c1(x,2); t=1+be; best=np.full(K,1e6); br=np.full(K,-1.); y0=y
    for rho,feas in zip(np.array(RL)[:,None]*np.maximum(1,eD),ok):
        cst=rho*(14-20/t)+4*eD; hh=np.where(cst>0,cst/np.maximum(20/t-6,1e-9),-1e9)*pi
        if not CON: hh=0*pi
        y=[(s1,s2,F1,F2,F3,B1+(hh-2*pi*(1-rho))*F1,B2+(hh-2*pi*(1-rho))*F2,B3+(hh-2*pi*(1-rho))*F3) for s1,s2,F1,F2,F3,B1,B2,B3 in y0]
        def at(mu):
            v=0;f2=0
            for s1,s2,F1,F2,F3,B1,B2,B3 in y: b1=B1+mu*F1;b2=B2+mu*F2;b3=B3+mu*F3; dt=b1*b2-b3**2; y1=(b2*s1-b3*s2)/dt; y2=(b1*s2-b3*s1)/dt; bad=(b1<=0)|(dt<=0); v=np.where(bad,-1e9,v-(s1*y1+s2*y2)); f2=np.where(bad,1e9,f2+F1*y1**2+F2*y2**2+2*F3*y1*y2)
            return v-mu*fm**2,f2
        lo=np.full(K,-14.);hi=np.full(K,30.)
        for _ in range(14): md=.5*(lo+hi); up=at(np.exp(md))[1]>fm**2; lo=np.where(up,md,lo); hi=np.where(up,hi,md)
        val=np.maximum(at(0*fm)[0],at(np.exp(hi))[0]); r=np.where(feas&(A>0),-val/np.abs(A),1e6); br=np.where(r<best,rho,br); r=np.where(np.isfinite(r),r,1e6); best=np.minimum(best,r)
    none=(best>1e5)&np.isfinite(A); c2.br=br; return np.where(none,np.nan,best)     # no allowed value of rho in the list: skipped, not a failure

def cert(x):
    a,be=dec(np.clip(x[:5],-12,12)); f=np.interp(be,BG,FG)*.9999/(1+np.exp(-x[5])); return U(a,be,f,(1.,1.3,1.8))[0]
JOBS={'neg':(lambda x:ev(x),14,150),'neg_c':(lambda x:ev(x,0,0),14,150),'pos0':(c2,17,60),'pos1':(c2,17,60),'pos0_c':(c2,17,60),'pos1_c':(c2,17,60),'cert':(cert,6,24)}
def job(q):
    global REG,CON
    nm,seed,sec=q; h0,n,W=JOBS[nm]; REG=int('1' in nm); CON=int(not nm.endswith('_c')); g=np.random.default_rng(seed); SKIP[0]=0
    def h(x):
        try: v=h0(x)
        except np.linalg.LinAlgError:
            v=np.full(x.shape[1],np.nan)
            for q in range(x.shape[1]):
                try: v[q]=h0(x[:,q:q+1])[0]
                except np.linalg.LinAlgError: pass
        bad=~np.isfinite(v); SKIP[0]+=int(bad.sum()); return np.where(bad,-9.,v)
    print('START',nm,seed,flush=True)
    t0=time.time(); top=-9; xb=None; tot=0; rounds=0
    while time.time()-t0<sec:
        x=g.normal(size=(n,W))*g.choice([.8,1.5,2.5]); f=h(x); s=np.full(W,.6); it=0; rounds+=1; tot+=W
        while time.time()-t0<sec and it<2500:
            it+=1; d=g.normal(size=(n,W))*(g.random((n,W))<.4)
            if it%3==0: a=g.integers(W,size=W); b=g.integers(W,size=W); d=(x[:,a]-x[:,b])*.6/np.maximum(s,1e-9)
            y=x+s*d; fy=h(y); ok=fy>f; x=np.where(ok,y,x); f=np.where(ok,fy,f); s=np.clip(np.where(ok,s*1.3,s*.92),1e-5,1.5)
        i=int(np.argmax(f))
        if f[i]>top: top=float(f[i]); xb=x[:,i].copy()
    print('RESULT',nm,'seed',seed,'rounds',rounds,'starts',tot,'max ratio %.5f'%top,'skipped',SKIP[0],'(must exceed 1)' if nm.endswith('_c') else '(must stay below 1)','x',np.round(xb,4).tolist(),flush=True); return nm,top
if __name__=='__main__':
    sec=float(sys.argv[1]) if len(sys.argv)>1 else 600.; pr=int(sys.argv[2]) if len(sys.argv)>2 else 4; seeds=int(sys.argv[3]) if len(sys.argv)>3 else 4
    names=sys.argv[4:] or list(JOBS); L=[(nm,sd,sec*(1 if not nm.endswith('_c') else .2)) for sd in range(1,seeds+1) for nm in names]
    r=[job(q) for q in L] if pr==1 else Pool(pr).map(job,L,chunksize=1); good=True
    for nm in names: m=max(t for a,t in r if a==nm); g=(m>1) if nm.endswith('_c') else (m<1); good&=g; print('SUMMARY',nm,'%.5f'%m,'as expected' if g else 'NOT as expected')
    print('LAST search',names,'ALL=%s'%good); sys.exit(0 if good else 1)
