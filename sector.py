# fast potential, gradient and Hessian on the 22 scalars invariant under the sign changes S1, S2: every tensor is kept in 4 x 4 blocks of 16^3
import numpy as np, itertools
from kk import P, ix, sl8, four, perm_sign
SG8=np.array([[1,1,1,-1,-1,-1,-1,1],[1,-1,-1,1,1,-1,-1,1]])
c28=np.array([int(SG8[0,i]*SG8[0,j]<0)+2*int(SG8[1,i]*SG8[1,j]<0) for i,j in P]); c56=np.r_[c28,c28]
SL=[np.nonzero(c56==c)[0] for c in range(4)]; NC=[len(s) for s in SL]                      # 8, 16, 16, 16
E8=np.eye(8)
def embedding():      # X_M as 56 x 56 matrices: rotations and translations of ISO(7), magnetic part -c times the translations, c = 1
    X=np.zeros((56,56,56))
    for m,(a,b) in enumerate(P):
        if b<7: X[m]=sl8(np.outer(E8[a],E8[b])-np.outer(E8[b],E8[a]))
        else: X[m]=sl8(np.outer(E8[a],E8[7])); X[28+m]=-X[m]
    return X
def symmetric():      # 70 symmetric generators, Tr = 1
    B=[]
    for i,j in P: L=np.zeros((8,8)); L[i,j]=L[j,i]=1; B.append(sl8(L))
    for k in range(1,8): B.append(sl8(np.diag([1.]*k+[-k]+[0.]*(7-k))))
    for q in itertools.combinations(range(8),4):
        if 7 in q: r=tuple(k for k in range(8) if k not in q); B.append(four(q)+perm_sign(q+r)*four(r))
    return np.array([b/np.linalg.norm(b) for b in B])
def cut(M):           # 56 x 56 matrix (class preserving) to four 16 x 16 blocks
    o=np.zeros((4,16,16))
    for c in range(4): o[c,:NC[c],:NC[c]]=M[np.ix_(SL[c],SL[c])]
    return o
def cutg(M):          # same for a group element: identity on the unused places
    o=cut(M); o[0,range(NC[0],16),range(NC[0],16)]=1; return o
def glue(D):
    M=np.zeros((56,56))
    for c in range(4): M[np.ix_(SL[c],SL[c])]=D[c,:NC[c],:NC[c]]
    return M
X=embedding(); BB=symmetric()
inside=[k for k,b in enumerate(BB) if not b[c56[:,None]!=c56[None,:]].any()]; b=BB[inside]; n=len(b); bc=np.array([cut(p) for p in b])   # n = 22
XB=np.zeros((4,4,16,16,16)); D=[(c,d,c^d) for c in range(4) for d in range(4)]
for c,d,e in D: XB[c,d,:NC[c],:NC[d],:NC[e]]=X[np.ix_(SL[c],SL[d],SL[e])]
assert abs((XB**2).sum()-(X**2).sum())<1e-9
CE=np.array([[c^d for d in range(4)] for c in range(4)]); I4=np.arange(4)[:,None]
def swap(Y):          # Y_ab^c -> Y_ac^b
    return Y[...,I4,CE,:,:,:].swapaxes(-1,-2)
def ex(phi):          # exp of an element of the sector, blockwise
    w,U=np.linalg.eigh(np.tensordot(phi,bc,(0,0))); return (U*np.exp(w)[:,None,:])@U.swapaxes(1,2)
def dress(S):
    Si=np.linalg.inv(S); Y=np.einsum('cam,cdmnp->cdanp',Si,XB,optimize=True); Y=Si[None,:,None]@Y; return Y@S[CE][:,:,None]
def dl(W):            # variations under the 22 generators
    t=W[None]@bc[:,CE][:,:,:,None]; t=t-bc[:,None,:,None]@W[None]
    return t-np.einsum('kcae,cdebg->kcdabg',bc,W,optimize=True)
def pot(S): Y=dress(S); return float(np.sum(Y*(Y+7*swap(Y)))/672)
def gh(S):
    Y=dress(S); q=(Y+7*swap(Y))/672; dY=dl(Y); g=2*dY.reshape(n,-1)@q.ravel(); V=float(np.sum(Y*q)); f=dY.reshape(n,-1)
    m=dl(q).reshape(n,-1)@f.T; h=2*(f@((dY+7*swap(dY)).reshape(n,-1)/672).T)+m+m.T; return V,g,h
VG=-5.819326062; U=4.0                                       # V in the units of 2011.08542 is 4 times this one
def newton(S,itmax=30,cap=1.2,tol=1e-12):
    for it in range(itmax):
        V,g,h=gh(S); r=np.linalg.norm(g)/abs(V)
        if not np.isfinite(r) or abs(V)>1e4: return None
        w,Q=np.linalg.eigh(h)
        if r<tol: return dict(S=S,V=U*V,g=r,it=it,w=w,Q=Q)
        k=Q.T@g; m=abs(w)>1e-7*abs(w).max(); st=-(Q[:,m]*(k[m]/w[m])).sum(1); l=np.linalg.norm(st); S=S@ex(st*min(1,cap/l))
        if it%8==7: w_,O=np.linalg.eigh(S@S.swapaxes(1,2)); S=(O*np.sqrt(w_)[:,None,:])@O.swapaxes(1,2)      # symmetric representative, keeps S well conditioned
    return None
