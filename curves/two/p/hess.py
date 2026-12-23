"""Hessian on the 33 O4-even left-invariant scalars, RIGHT field space: 16 metric (h_ii, h_ij with i,j transverse), dilaton, B_4i (5), C_4, C_ijk with i,j,k transverse to E (10).
V''(i,j) from amplitudes: for a block A (weight 1/4): V''=<X,X>*... see NOTES 1.  frame 1..6 -> 0..5, E=4."""
import sys,os,numpy as np
C2B=os.path.join(os.environ['QG_WORK'],'three/p'); sys.path.insert(0,C2B); sys.dont_write_bytecode=True
from full33 import form,tens,wedge,dform,act
from itertools import combinations
O=[1,2,3,5,6]; fac=[1,1,2,6,24]
def fields(c3='right'):
    L=[('d','d',1.)]; e=lambda i,j:np.array([[1. if (a,b) in((i,j),(j,i)) else 0. for b in range(1,7)] for a in range(1,7)])
    L+=[('h%d%d'%(i,i),'h',e(i,i)) for i in range(1,7)]+[('h%d%d'%(i,j),'h',e(i,j)) for i,j in combinations(O,2)]+[('B4%d'%i,'B',form(2,{(4,i):1.})) for i in O]+[('C4','C1',form(1,{(4,):1.}))]
    L+=[('C%d%d%d'%I,'C3',form(3,{I:1.})) for I in (combinations(O,3) if c3=='right' else [(4,i,j) for i,j in combinations(O,2)])]
    return L
KIN=lambda nm:2. if nm=='d' else (1. if nm[0]=='h' and nm[1]==nm[2] else (2. if nm[0]=='h' else .5))   # kinetic matrix K with mass^2 = V''(u,u)/K(u,u), K = 2d^2+tr h^2+(1/2)B^2+(1/2)C^2
def hess(D,c3='right'):
    f,H,F2,F4=tens(D); t4,T=D['t4'],D['T']; L=fields(c3); N=len(L); Z={'f':0*f,'H':0*H,'F2':0*F2,'F4':0*F4}; A0=dict(f=f,H=H,F2=F2,F4=F4); w=dict(f=1/8,H=1/4/6,F2=1/4/2,F4=1/4/24)
    X=[];A1=[];dd=np.zeros(N);hh=np.zeros((N,6,6))
    for k,(nm,ty,v) in enumerate(L):
        a={b:0*A0[b] for b in A0}
        if ty=='d': dd[k]=1
        if ty=='h': hh[k]=v
        if ty=='B': a['H']=dform(f,v); a['F4']=wedge(v,F2)
        if ty=='C1': a['F2']=dform(f,v); a['F4']=-wedge(H,v)
        if ty=='C3': a['F4']=dform(f,v)
        tr=np.trace(hh[k]); x={b:(dd[k]*(1 if b in'fH' else 2)+(0 if b in 'fH' else tr/2))*A0[b]+(act(hh[k],A0[b],b=='f') if ty=='h' else 0)+a[b] for b in A0}
        X.append(np.concatenate([(x[b]*np.sqrt(w[b])).ravel() for b in A0])); A1.append(np.concatenate([(a[b]*np.sqrt(w[b])).ravel() for b in A0]))
    X=np.array(X);A1=np.array(A1);a0=np.concatenate([(A0[b]*np.sqrt(w[b])).ravel() for b in A0])
    K=np.einsum('abc,bad->cd',f,f); I=np.eye(6); g=2*X@a0; M=4*X@X.T-2*A1@A1.T
    m=dd[:,None,None]*I-hh; M+=.25*4*np.einsum('ab,ibc,jca->ij',K,m,m); g+=.25*2*np.einsum('ab,iba->i',K,m)
    M=(M+M.T)/2; iC=[k for k in range(N) if L[k][0]=='C4'][0]; dC=dform(f,L[iC][2])
    for k in range(N):                      # second order B ^ dC_1 in F4
        if L[k][1]=='B': y=2*w['F4']*(F4*wedge(L[k][2],dC)).sum(); M[k,iC]+=y; M[iC,k]+=y
    tr=np.einsum('iaa->i',hh); e=3*dd-tr/2+hh[:,3,3]; g-=.5*t4*e; M-=.5*t4*np.outer(e,e)
    e=3*dd-tr/2+np.einsum('iaa->i',hh[:,:3,:3]); g+=.5*T*e; M+=.5*T*(np.outer(e,e)+2*np.einsum('iab,jab->ij',hh[:,:3,3:],hh[:,:3,3:]))
    V=a0@a0+.25*np.trace(K)-.5*t4+.5*T
    return V,g,M,[l[0] for l in L]
def spec(D,c3='right'):
    V,g,M,n=hess(D,c3); s=np.array([KIN(x) for x in n])**-.5; e,U=np.linalg.eigh(s[:,None]*M*s); return V,abs(g).max(),e,s[:,None]*U,n
