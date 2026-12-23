"""Floating-point search for the parameters that certify.py checks. Proves nothing."""
import numpy as np
from static import hole,fK,yc_of,threshold
def fields(n,l,A,d,M=140):
    """A,d shape (J,): y grid (J,M) from tiny to y_c"""
    N,m,k2,qe,le,be,lam,q=hole(n,l,A,d); yc=yc_of(n,qe,be,d); L=np.log(yc*(1-1e-9)/1e-5)
    y=1e-5*np.exp(L[:,None]*np.linspace(0,1,M)); s=1/(1+y); c=lambda z:z[:,None]
    f=y*fK(n,y,c(qe),c(be),c(d)); r2=s**(-2/N); X=1-lam+q
    rf=-2*c(lam)*r2+N*c(X)*s-2*N*c(q)*s*s; H=m+n*c(A)*s/2; w=1-m/H; U=k2*(1-2*N/n*w)
    return N,y,s,f,rf,H,w,U,yc,L
def best_u(n,l,A,d,ps,ys):
    N,y,s,f,rf,H,w,U,yc,L=fields(n,l,A,d); best=np.full(len(A),9.); arg=np.zeros((len(A),2))
    for p in ps:
        for y0 in ys:
            z=y+y0; e=(z/z[:,:1])**(-2*p)*(N*p*p*f/z**2+U*s*s/N)/H**2*y; t=e.sum(1)/np.abs(e).sum(1)
            b=t<best; best[b]=t[b]; arg[b]=(p,y0)
    return best,arg
def best_s(n,l,A,d,K,rng,base=None,sig=.35):
    """random search for (p,y0,p2,y2) that makes min C/(scale) largest"""
    N,y,s,f,rf,H,w,U,yc,L=fields(n,l,A,d,90); J=len(A); best=np.full(J,-9e9); arg=np.zeros((J,4)) if base is None else base.copy()
    for k in range(K):
        if base is None and k<K//2:
            c=np.stack([rng.uniform(.1,1.3,J),np.exp(rng.uniform(-4.5,.7,J)),rng.uniform(-.2,1.,J)*rng.integers(0,2,J),np.exp(rng.uniform(-1,5,J))],1)
        else:
            g=rng.normal(size=(J,4))*sig*rng.uniform(0,1,(J,1)); c=np.stack([arg[:,0]*np.exp(g[:,0]),arg[:,1]*np.exp(g[:,1]),arg[:,2]+.5*g[:,2],np.maximum(arg[:,3],.05)*np.exp(g[:,3])],1)
        p,y0,p2,y2=[c[:,i:i+1] for i in range(4)]; a,b=1/(y+y0),1/(y+y2)
        G=N*(1+y)*(p*a-p2*b); rG=N*N*(1+y)*(p*a*a*(y0-1)-p2*b*b*(y2-1))
        C=(U+rf*G+f*(rG+N*(2*w-1)*G-G*G)).min(1); q=C>best; best[q]=C[q]; arg[q]=c[q]
    return best,arg
