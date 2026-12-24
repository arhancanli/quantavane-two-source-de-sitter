import numpy as np, itertools
R2=2**-.5
def tens(x):
    """fourth order tensor T[i,j,k,l], Q(Y,Z)=T_ijkl Y_ij Z_kl ; axes 0,1,2 = edges 12,13,14, axes 3,4,5 = partners 34,24,23. x may be complex (complex step)"""
    x=np.asarray(x); c,s=np.cosh(2*x),np.sinh(2*x); P=c.prod(); pi=s.prod(); S=(s*s).sum(); T=np.zeros((6,)*4,dtype=x.dtype)
    def add(i,j,k,l,v):   # v*Y_ij*Y_kl symmetrised
        for a,b in ((i,j),(j,i)):
            for d,e in ((k,l),(l,k)): T[a,b,d,e]+=v/8; T[d,e,a,b]+=v/8
    for r in range(3): add(r,r,r,r,P); add(r+3,r+3,r+3,r+3,P); add(r,r,r+3,r+3,-2*pi-2); add(r,r+3,r,r+3,4+S)
    for u in range(3):
        i,j=[k for k in range(3) if k!=u]; C1,C2,S1,S2=c[0]*c[u+1],c[i+1]*c[j+1],s[0]*s[u+1],s[i+1]*s[j+1]; g2=s[i+1]**2+s[j+1]**2; g1=s[0]**2+s[u+1]**2; I,J=i+3,j+3
        add(i,j,i,j,C1*(4+g2)); add(I,J,I,J,C1*(4+g2)); add(i,j,I,J,-2*S1*g2+4*S2); add(i,J,i,J,C2*(4+g1)); add(j,I,j,I,C2*(4+g1)); add(i,J,j,I,-2*S2*g1+4*S1)
        add(i,i,j,j,-2*C1); add(I,I,J,J,-2*C1); add(i,i,J,J,-2*C2); add(j,j,I,I,-2*C2); add(i,I,j,J,-4*S1-4*S2)
    return T
def both(x):
    x=np.asarray(x,float); Q=tens(x); dQ=[]
    for u in range(4): y=x.astype(complex); y[u]+=1e-30j; dQ.append(tens(y).imag/2e-30)   # d/d(2x_u)
    return Q,np.array(dQ)
def ev(T,Y,Z): return np.einsum('ijkl,ij,kl',T,Y,Z)
def maxpair(F,rng,nst=40,it=25):
    """max of F(pp,nn) over orthonormal p,n by alternating eigenvectors (vectorised over starts)"""
    p=rng.normal(size=(nst,6)); p/=np.linalg.norm(p,axis=1)[:,None]; best=-np.inf
    for _ in range(it):
        A=np.einsum('ijkl,ai,aj->akl',F,p,p); Pr=np.eye(6)-p[:,:,None]*p[:,None,:]; B=Pr@A@Pr-1e3*(p[:,:,None]*p[:,None,:]); w,v=np.linalg.eigh(B); n=v[:,:,-1]; val=w[:,-1]; q=p; p=n
    k=val.argmax(); return val[k],q[k],p[k]
