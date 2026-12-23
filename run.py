# usage: python run.py classes SECONDS SEED | crit SECONDS SEED | full SECONDS SEED      (one thread; prints RESULT lines, one JSON object each)
import sys, json, time
from d5lib import *
mode,TL,seed=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]); t0=time.time(); rng=np.random.default_rng(seed); left=lambda:TL-(time.time()-t0)
def out(**k): print('RESULT '+json.dumps(k),flush=True)
def simple():        # simple root vectors of e6: SL(6) chain 0..4 and the (20,2) root attached to the middle
    E=[]
    def add(a,b): R=np.zeros((27,27)); R[a,b]=1; t=proj(R); E.append(t/abs(t).max())
    for i in range(5): add(ib(i,0),ib(i+1,0))
    R=np.zeros((27,27)); R[ib(3,1),ia[4,5]]=1; t=proj(R); E.append(t/abs(t).max()); return E
E0=simple(); H0=[a@a.T-a.T@a for a in E0]; Cm=np.array([[round(np.trace(H0[i]@H0[j])/6) for j in range(6)] for i in range(6)])
classes={'3A1':[0,2,4],'A2':[0,1],'A2+A1':[0,1,3],'2A2':[0,1,3,4],'A2+2A1':[1,2,4,5],'2A2+A1':[0,1,3,4,5],'A3+A1':[0,1,2,4],'A4':[0,1,2,3],'2A1':[0,2]}
iu=np.triu_indices(27,1); B0=np.zeros((351,27,27)); B0[np.arange(351),iu[0],iu[1]]=1; B0[np.arange(351),iu[1],iu[0]]=-1; B0/=np.sqrt(2)
def sl2(idx):
    c=np.linalg.solve(Cm[np.ix_(idx,idx)].astype(float),2*np.ones(len(idx))); E=sum(np.sqrt(x)*E0[i] for x,i in zip(c,idx)); H=sum(x*H0[i] for x,i in zip(c,idx)); assert abs(E@E.T-E.T@E-H).max()<1e-9; return E,H
def lm(Qt,ell,n,N,iters,mask,dl):      # complex Gauss-Newton with damping: x Q_r x = 0, ell.x = 1
    x=(rng.normal(size=(N,n))+1j*rng.normal(size=(N,n)))*mask; x/=(x@ell)[:,None]; lam=np.full(N,1e-1)
    def f(x): qx=np.einsum('rij,Nj->Nri',Qt,x,optimize=True); return np.concatenate([np.einsum('Nri,Ni->Nr',qx,x),(x@ell-1)[:,None]],1),qx
    r,qx=f(x); nn=(abs(r)**2).sum(1)
    for _ in range(iters):
        J=np.concatenate([2*qx,np.broadcast_to(ell,(N,1,n))],1)*mask[:,None,:]; Jh=J.conj().transpose(0,2,1); A_=Jh@J+lam[:,None,None]*np.eye(n); dx=-np.linalg.solve(A_,Jh@r[...,None])[...,0]*mask; y=x+dx; r2,q2=f(y); n2=(abs(r2)**2).sum(1); ok=n2<nn
        x[ok]=y[ok]; r[ok]=r2[ok]; qx[ok]=q2[ok]; nn[ok]=n2[ok]; lam=np.where(ok,lam*.1,lam*8).clip(1e-13,1e8)
        if (nn<1e-24).all() or dl()<0: break
    return x,nn
def run_class(name,budget,N):
    t1=time.time(); idx=classes[name]; E,H=sl2(idx); M=(lambda a:a@a.T)(np.concatenate([act(E,B0),act(E.T,B0)],2).reshape(351,-1)); w_,u_=np.linalg.eigh(M); U=np.tensordot(u_[:,w_<1e-8].T,B0,1); n=len(U)
    tU=th(U); C=np.einsum('imn,jan->ijma',U,tU,optimize=True).reshape(n,n,-1); C=(C+C.transpose(1,0,2))/2; R=rng.normal(size=(C.shape[2],min(C.shape[2],2*n+60)))/20; Qt=(C@R).transpose(2,0,1)
    s1=np.stack([coef(E),coef(E.T),coef(H)]); L=np.einsum('ka,iam->ikm',s1,tU).reshape(n,-1)     # s1-component of Theta (linear map on U)
    q=np.linalg.svd(L)[1]; m3=int((q>1e-8).sum())
    tor=[h for h in np.linalg.svd(Cm[idx].astype(float))[2][len(idx):]]; HH=[sum(c*H0[i] for i,c in enumerate(h)) for h in tor]        # Cartan part of the centraliser
    wt=np.zeros((n,0)); 
    if HH:
        X=sum(rng.normal()*h for h in HH); ax=np.einsum('imn,jmn->ij',U,act(X,U)); e_,v_=np.linalg.eigh((ax+ax.T)/2); U=np.tensordot(v_.T,U,1); Qt=np.einsum('ia,rij,jb->rab',v_,Qt,v_,optimize=True); L=v_.T@L; wt=np.round(e_,6)
    tab={}; tot=0
    while time.time()-t1<budget and left()>0:
        mask=np.ones((N,n))
        if HH:
            lev=np.unique(wt)
            for k in range(N):
                if rng.random()<.7: keep=rng.random(len(lev))<rng.choice([.4,.7]); mask[k]=np.isin(wt,lev[keep])
        ell=L@rng.normal(size=L.shape[1]); ell/=np.linalg.norm(ell); good=abs(mask@abs(ell))>1e-9; mask=mask[good]
        if not len(mask): continue
        with np.errstate(all='ignore'): x,nn=lm(Qt,ell.astype(complex),n,len(mask),40,mask,lambda:min(left(),budget-(time.time()-t1)))
        tot+=len(mask)
        for y,m in zip(x,nn):
            if m<1e-20 and np.linalg.norm(y)<1e4:
                Z=np.tensordot(y,U,1); Z/=np.linalg.norm(Z); 
                if abs(con(Z)).max()>1e-9: continue
                a,b,k,ds,orb=info(Z,1e-6); key=(a,b,k,orb,'closed' if ds>1e-4 else 'in g.Theta'); z=tab.setdefault(key,[0,ds]); z[0]+=1; z[1]=max(z[1],ds)
            if left()<0 or time.time()-t1>budget: break
    out(mode='class',name=name,dimU=n,adj_mult=m3,starts=tot,types=[dict(dim_g0=k[0],rank_Z=k[1],rank_Killing=k[2],orbit=k[3],kind=k[4],count=v[0],max_dist='%.1e'%v[1]) for k,v in sorted(tab.items(),reverse=True)])
def theta0(k):
    if k=='SU(3,1)': return Zf(0,1,2)+Zf(3,4,5)+.7*(Zm(6,7)-Zm(8,9))
    p=int(k[3]); return Y2Z(np.diag([1.]*p+[-1.]*(6-p)))
def crit():
    nrm=(lambda h:-4/(np.linalg.eigvalsh(h[2])[0]*6/abs(h[0])))(hess(Y2Z(np.eye(6)))); names=['SO(3,3)','SU(3,1)','SO(4,2)','SO(5,1)','SO(6,0)']; n=0; tab={}; st={k:[0,0] for k in names}
    while left()>0:
        k=names[n%5]; n+=1; Z=theta0(k); assert abs(con(Z)).max()<1e-10; c=rng.normal(size=42); g_=expP(c/np.linalg.norm(c)*rng.uniform(.2,4)); Z=g_@Z@g_.T; z0=np.linalg.norm(Z); lam=1e-2; v,g,H=hess(Z); st[k][0]+=1; f=(g@g)/(Z**2).sum()**2
        for it in range(150):
            if left()<0: return tab,st
            s2=(Z**2).sum(); h=H/s2; p=-np.linalg.solve(h@h+lam*np.eye(42),h@g/s2); q=np.linalg.norm(p); p*=min(1,.7/q); g_=expP(p); Y=g_@Z@g_.T; v2,g2,H2=hess(Y); f2=(g2@g2)/(Y**2).sum()**2
            if f2<f: Z,v,g,H,f=Y,v2,g2,H2,f2; lam=max(lam*.2,1e-14)
            else: lam*=6
            if f<1e-22 or lam>1e8 or np.linalg.norm(Z)>1e5*z0: break
        if f<1e-18:
            st[k][1]+=1; s2=(Z**2).sum(); mink=abs(v)/s2<1e-7; m=np.linalg.eigvalsh(H)*nrm*(6/abs(v) if not mink else 1/s2); a=A1frac(Z); key=(k,'Mink' if mink else 'dS' if v>0 else 'AdS',round(a,4)); z=tab.setdefault(key,[0,round(float(m[0]),4),int((m<-1e-5).sum()),[round(float(q),3) for q in m[:6]]]); z[0]+=1
    return tab,st
def full():        # random real solutions of the constraint in the whole 351
    tB=th(B0); tab={}; n=0
    while left()>0:
        n+=1; x=rng.normal(size=351)*rng.choice([.02,.1,.5]); 
        if rng.random()<.8:        # start near the part invariant under / graded by a random torus element
            h=sum(rng.integers(-2,3)*a for a in H0); W=act(h,B0); W=np.einsum('imn,jmn->ij',B0,W); e_,v_=np.linalg.eigh(W); lv=np.unique(np.round(e_)); y=v_.T@x; y*=np.where(np.isin(np.round(e_),lv[rng.random(len(lv))<.35]),1,.02); x=v_@y
        if np.linalg.norm(x)<1e-9: continue
        x/=np.linalg.norm(x); lam=1e-2; F=lambda x:(lambda Z,t:(np.einsum('mn,an->ma',Z,t).ravel(),Z,t))(np.tensordot(x,B0,1),np.tensordot(x,tB,1)); r,Z,t=F(x); nn=r@r
        for it in range(200):
            if left()<0: return tab,n
            J=(np.einsum('imn,an->ima',B0,t,optimize=True)+np.einsum('mn,ian->ima',Z,tB,optimize=True)).reshape(351,-1); A_=J@J.T; dx=-np.linalg.solve(A_+lam*np.eye(351),J@r); r2,Z2,t2=F(x+dx); n2=r2@r2
            if n2<nn: x=x+dx; r,Z,t,nn=r2,Z2,t2,n2; lam=max(lam*.2,1e-13)
            else: lam*=6
            if nn<1e-24*(x@x)**2 or lam>1e6: break
        if nn<1e-22*(x@x)**2 and x@x>1e-6:
            Z=np.tensordot(x/np.linalg.norm(x),B0,1); a,b,k,ds,orb=info(Z,1e-6); key=(a,b,k,orb,'closed' if ds>1e-4 else 'in g.Theta'); z=tab.setdefault(key,[0,0.]); z[0]+=1; z[1]=max(z[1],ds)
    return tab,n
if mode=='classes':
    names=[k for k in classes] if len(sys.argv)<5 else sys.argv[4].split(',')
    for i,k in enumerate(names): run_class(k,left()/(len(names)-i),int(sys.argv[5]) if len(sys.argv)>5 else 24)
elif mode=='crit':
    tab,st=crit(); out(mode='crit',seed=seed,starts_and_hits=st,points=[dict(gauging=k[0],type=k[1],A1_fraction=k[2],count=v[0],min_m2L2=v[1],tachyons=v[2],lowest=v[3]) for k,v in sorted(tab.items())])
else:
    tab,n=full(); out(mode='full',seed=seed,starts=n,types=[dict(dim_g0=k[0],rank_Z=k[1],rank_Killing=k[2],orbit=k[3],kind=k[4],count=v[0],max_dist='%.1e'%v[1]) for k,v in sorted(tab.items(),reverse=True)])
print('done %.1f s'%(time.time()-t0))
