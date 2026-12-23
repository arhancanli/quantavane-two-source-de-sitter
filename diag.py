# information only: least squares for the linear term over the contraction patterns at the G2 point against eq. (17), and the Goldstone identity at the SU(3) point (a)
import ops,sys; from ops import *
np.set_printoptions(linewidth=200,suppress=True,precision=6)
X=Xtensor(1.0); T0=time.time(); say=lambda *a: print('[%.0f]'%(time.time()-T0),*a,flush=True)
rot=[ix[p] for p in rotp]; nm=['Na','Nc','Q1']; f32=lambda v: [float(np.round(x,6)) for x in v]
d=data(X,point(np.full(7,2**(-4/3)*(-1+3**.5*1j)),X)); L2=-1.5/d['V']; S=point(np.full(7,2**(-4/3)*(-1+3**.5*1j)),X)
Xm=X[rot]; C=np.array([(x@S-S@x).ravel() for x in Xm]); w,U=np.linalg.eigh(C@C.T); st=U[:,w<1e-8*w.max()].T; say('stabiliser dimension (want 14)',len(st))
B=d['B']; E=lambda a,b: np.outer(np.eye(7)[a],np.eye(7)[b]); vec=np.array([sum(g[m]*(E(a,b)-E(b,a)) for m,(a,b) in enumerate(rotp)) for g in st])
sc=-14/np.einsum('gab,gba->',vec,vec); say('scale so that C(7) = 2',sc)
Gm=np.einsum('gm,mab->gab',st,Xm); rho=np.einsum('iab,gjba->gij',B,np.einsum('gab,jbc->gjac',Gm,B,optimize=True)-np.einsum('jab,gbc->gjac',B,Gm,optimize=True),optimize=True)
tar=3*sc*np.einsum('gm,gij->mij',st,rho)/L2; M=np.array([d[k].ravel() for k in nm]).T
c,r,rk,sv=np.linalg.lstsq(M,tar.ravel(),rcond=1e-9); say('G2: coefficients of',nm,f32(c),'rank',rk,'singular values',sv,'relative residual',np.linalg.norm(M@c-tar.ravel())/np.linalg.norm(tar))
T1=np.array([a.toarray() for a in fock(1,1)[1]])
z,_=newtonvac(np.array([a+1j*b for a,b in VAC['a']])); da=data(X,point(z,X)); say('point a level 0',[f32(x) for x in np.unique(np.round(np.linalg.eigvalsh(24*da['H']*(-1.5/da['V'])),4)+0.0,return_counts=True)])
for name,dd in (('G2',d),('a',da)):
    base=np.kron(24*dd['H']+dd['Pi0'].T@dd['Pi0']/6,np.eye(7))+np.kron(np.eye(70),-np.einsum('ij,iab,jbc->ac',dd['G'],T1,T1))
    for f in (12,-12):
        Pi=np.kron(dd['Pi0'],np.eye(7))+f*np.einsum('mai,mxy->axiy',dd['Pi1'],T1).reshape(392,490); rhs=(Pi.T@(Pi@Pi.T)/6-base@Pi.T).ravel(); cols=np.array([(np.einsum('mij,mab->iajb',dd[k],T1).reshape(490,490)@Pi.T).ravel() for k in nm]).T
        c,r,rk,sv=np.linalg.lstsq(cols,rhs,rcond=1e-9); say(name,'Goldstone identity A Pi^T = Pi^T Pi Pi^T / 6, factor in Pi',f,'coefficients',f32(c),'rank',rk,'residual',np.linalg.norm(cols@c-rhs)/np.linalg.norm(rhs))
