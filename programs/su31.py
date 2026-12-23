# SU(3,1): the 21 of SU*(6) that contains its embedding tensor; V on it; the commuting generators in (14',2)
import sys; sys.path.insert(0,'.')
import time; t0=time.time(); import numpy as np
from e6 import *; from d5lib import Zf,Zm
e=E6(); Pi=A1proj(e); p=e.P; k=e.K; T=np.concatenate([p,k]); PT=Pi.T@Pi
def nul(M,tol=1e-9): u,s,vt=np.linalg.svd(M); r=(s>tol*s[0]).sum(); return vt[r:],r
def span(L,tol=1e-9): u,s,vt=np.linalg.svd(L.reshape(len(L),-1),full_matrices=False); return vt[s>tol*s[0]]
def form(Zs): # bilinear form of V on a list of tensors
    z=np.array(Zs).reshape(len(Zs),-1); a=z@Pi.T; return z@z.T-3*a@a.T
br=lambda a,b:a@b-b@a
def setup():
    Z=Zf(0,1,2)+Zf(3,4,5)+.7*(Zm(6,7)-Zm(8,9)); Z=Z/np.linalg.norm(Z)
    act_=act(T,Z).reshape(78,729); st,_=nul(act_.T); S=np.tensordot(st,T,1)      # stabilizer
    w,u=np.linalg.eigh(-Z@Z); PU=u[:,w<1e-10]@u[:,w<1e-10].T
    c,_=nul((PU@S).reshape(len(S),729).T); s2=np.tensordot(c,S,1)               # su(2)
    com=np.concatenate([np.array([br(x,t) for t in T]).reshape(78,729) for x in s2],1); c,_=nul(com.T); h6=np.tensordot(c,T,1)   # su*(6)
    return Z,S,s2,h6,PU
if __name__=='__main__':
    Z,S,s2,h6,PU=setup(); print('stabilizer',len(S),'dim U',round(np.trace(PU)),'su2',len(s2),'compact' if all(np.abs(x+x.T).max()<1e-9 for x in s2) else '?','commutant',len(h6))
    g=2*act(p,Z).reshape(42,729)@(Z-3*(Z.ravel()@PT).reshape(27,27)).ravel(); print('V %.1e grad %.1e'%(form([Z])[0,0],abs(g).max()))
    a1=act(h6,Z); a2=np.concatenate([act(x,a1) for x in h6[:6]]); R=span(np.concatenate([Z[None],a1,a2])); print('H-module of Z: dim',len(R),'V on it: max |entry| %.1e'%abs(form(R)).max())
    H=np.concatenate([h6,s2]).reshape(-1,729); q,_=nul(H@T.reshape(78,729).T); Q=np.tensordot(q,T,1); sy=Q+Q.transpose(0,2,1); pq=span(sy).reshape(-1,27,27); print('p cap q',len(pq))
    rng=np.random.default_rng(1); c=np.tensordot(rng.normal(size=len(pq)),pq,1); n,_=nul(np.array([br(c,x) for x in pq]).reshape(len(pq),729).T); A=np.tensordot(n,pq,1); print('rank of A',len(A),'commuting %.1e'%max(abs(br(a,b)).max() for a in A for b in A))
    w,u=np.linalg.eigh(c); W=np.array([[u[:,i]@a@u[:,i] for a in A] for i in range(27)]); W=W[np.linalg.norm(W,axis=1)>1e-8]; print('non-zero weights',len(W),'lengths^2',set(np.round((W**2).sum(1),6)))
    w1=W[0]; w2=[v for v in W if abs(v@w1)<1e-8][0]; e1=(w1+w2)/2; fr=[e1]; # frame e_r with weights +-e_r+-e_s
    others=[v for v in W if abs(v@e1)<1e-8]; o1=others[0]; o2=[v for v in others if abs(v@o1)<1e-8 and abs((o1+v)@(w1-w2))+1 and np.linalg.norm(v-o1)>0 and np.linalg.norm(v+o1)>0]
    e2=(w1-w2)/2; fr.append(e2); oo=[v for v in W if abs(v@e1)<1e-8 and abs(v@e2)<1e-8]; o1=oo[0]; o2=[v for v in oo if abs(v@o1)<1e-8][0]; fr+= [(o1+o2)/2,(o1-o2)/2]; fr=np.array(fr); G=fr@fr.T; print('frame gram',np.round(G/G[0,0],6).tolist())
    ts=[np.tensordot(f/(f@f),A,1) for f in fr]; print('t^3=t',max(abs(t@t@t-t).max() for t in ts),'traces',[round(np.trace(t@t),4) for t in ts]); np.savez('su31.npz',ts=np.array(ts),R=R,Z=Z,h6=h6,s2=s2); print('%.2f'%(time.time()-t0))
