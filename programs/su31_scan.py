# real critical points of the SU(3,1) theory on the complete slice (x in R^4, Y in the 21), sign of V given. usage: su31_scan.py seed sign starts [seconds]
import sys,time; t0=time.time(); import numpy as np
from slice import f5
f=np.load('su31_coef.npz'); b=np.load('su31_basis.npz'); MI=f['idx']; CM=np.einsum('ki,mkl,lj->mij',b['B'],f['M']/b['scale'],b['B'],optimize=True); CM=np.where(abs(CM)<1e-11,0,CM)
g=np.load('su31.npz'); RB=(b['B'].T@g['R']).reshape(21,27,27); w,u=np.linalg.eigh(-g['Z'].reshape(27,27)@g['Z'].reshape(27,27)); W=u[:,w>1e-10]; ZB=np.einsum('ai,kab,bj->kij',W,RB,W,optimize=True); assert W.shape[1]==12
def newton(x,y,sg,its,tmax):
    B=len(x); act=np.arange(B); done=np.zeros(B,bool); c=.5*sg
    for it in range(its):
        if time.time()-t0>tmax: break
        X=x[act]; yy=y[act]; n=len(act); f0,d1,d2=f5(X); F=[f0[:,r,MI[:,r]] for r in range(4)]; D=[d1[:,r,MI[:,r]] for r in range(4)]; E=[d2[:,r,MI[:,r]] for r in range(4)]
        My=(yy@CM.reshape(43*21,21).T).reshape(n,43,21); q=np.einsum('bmk,bk->bm',My,yy); w0=F[0]*F[1]*F[2]*F[3]; J=np.zeros((n,25,25)); R=np.zeros((n,25))
        P=np.einsum('bij,kjl->bkil',np.linalg.inv(np.tensordot(yy,ZB,1)),ZB,optimize=True); R[:,4:]=2*(w0[:,:,None]*My).sum(1)-c*np.einsum('bkii->bk',P); J[:,4:,4:]=2*(w0@CM.reshape(43,441)).reshape(n,21,21)+c*np.einsum('bkil,bmli->bkm',P,P,optimize=True)
        for r in range(4):
            G=[D[k] if k==r else F[k] for k in range(4)]; w=G[0]*G[1]*G[2]*G[3]; R[:,r]=(w*q).sum(1); v=2*np.einsum('bm,bmk->bk',w,My); J[:,r,4:]=v; J[:,4:,r]=v
            for k_ in range(r,4):
                G=[E[k] if k==r==k_ else D[k] if k in(r,k_) else F[k] for k in range(4)]; J[:,r,k_]=J[:,k_,r]=(G[0]*G[1]*G[2]*G[3]*q).sum(1)
        nr=np.linalg.norm(R,axis=1); ok=nr<1e-10; JT=J.transpose(0,2,1); st=np.linalg.solve(JT@J+(1e-3*np.minimum(1,nr)**2+1e-12)[:,None,None]*np.eye(25),-(JT@R[:,:,None]))[:,:,0]
        st/=np.maximum(1,np.maximum(np.linalg.norm(st[:,:4],axis=1)/.4,np.linalg.norm(st[:,4:],axis=1)/(.5*np.linalg.norm(yy,axis=1))))[:,None]; st[ok]=0; x[act]=X+st[:,:4]; y[act]=yy+st[:,4:]; done[act[ok]]=True
        bad=(np.abs(x[act]).max(1)>3)|~np.isfinite(nr); act=act[~ok&~bad]
        if len(act)==0: break
    return done,it
if __name__=='__main__':
    seed,sg,B=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=np.random.default_rng(seed); x=rng.normal(size=(B,4))*.7; y=rng.normal(size=(B,21))
    done,it=newton(x,y,sg,150,float(sys.argv[4]) if len(sys.argv)>4 else 1.6); inv=np.array([3*sg/abs(np.linalg.det(np.tensordot(a,ZB,1)))**(1/6) for a in y[done]]); print('sign',sg,'starts',B,'iterations',it,'converged',done.sum()); o={}
    for v,a,c_ in zip(inv,x[done],y[done]): o.setdefault(round(v,4),[]).append((a,c_))
    for v in sorted(o): a,c_=o[v][0]; print('V/|det|^(1/6) %.5f x%d'%(v,len(o[v])),'cosh2x',np.round(np.cosh(2*a),3),'V parts z,d,v',np.round([c_[16]**2+c_[19]**2+c_[20]**2,(c_[6:12]**2).sum(),(c_[:6]**2).sum()+(c_[12:16]**2).sum()+(c_[17:19]**2).sum()],3))
    print('%.2f'%(time.time()-t0))
