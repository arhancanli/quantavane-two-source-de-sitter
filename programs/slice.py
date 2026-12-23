# V/12 for the SO(p,q) theories on the 25-parameter slice as sum over 43 monomials in c_r=cosh 2x_r, s_r=sinh 2x_r with constant 21x21 matrices
import sys,itertools,numpy as np
idx=[(i,j) for i in range(6) for j in range(i,6)]
def Bas():
    b=np.zeros((21,6,6))
    for k,(i,j) in enumerate(idx): b[k,i,j]=b[k,j,i]=1.
    return b
BS=Bas()
# a monomial = 4 letters out of 0:1, 1:c, 2:s, 3:s^2, 4:cs
def mono():
    m=[(0,0,0,0),(2,2,2,2),(1,1,1,1)]+[tuple(3 if i==r else 0 for i in range(4)) for r in range(4)]
    for r,u in itertools.combinations(range(4),2):
        m+=[tuple(1 if i in(r,u) else 0 for i in range(4)),tuple(2 if i in(r,u) else 0 for i in range(4))]
        for t in range(4):
            if t not in(r,u): m+=[tuple(1 if i in(r,u) else 3 if i==t else 0 for i in range(4)),tuple(2 if i in(r,u) else 3 if i==t else 0 for i in range(4))]
    return m
MO=mono()
def f5(x):
    c,s=np.cosh(2*x),np.sinh(2*x); o=np.ones_like(c); z=0*c
    f=np.stack([o,c,s,s*s,c*s],-1); d=np.stack([z,2*s,2*c,4*c*s,2+4*s*s],-1); dd=np.stack([z,4*c,4*s,8+16*s*s,16*c*s],-1); return f,d,dd
Mi=np.array(MO)
def ev(x,CM):
    """x: (B,4) -> forms L (B,21,21), dL (B,4,21,21), ddL (B,4,4,21,21)"""
    f,d,dd=f5(x); F=np.stack([f[:,r,Mi[:,r]] for r in range(4)]); D=np.stack([d[:,r,Mi[:,r]] for r in range(4)]); E=np.stack([dd[:,r,Mi[:,r]] for r in range(4)])
    B=len(x); w0=F.prod(0); w1=np.empty((B,4,len(Mi)),complex); w2=np.empty((B,4,4,len(Mi)),complex)
    for r in range(4):
        G=F.copy(); G[r]=D[r]; w1[:,r]=G.prod(0)
        for u in range(4):
            K=F.copy()
            if u==r: K[r]=E[r]
            else: K[r]=D[r]; K[u]=D[u]
            w2[:,r,u]=K.prod(0)
    C=CM.reshape(len(Mi),-1); return (w0@C).reshape(B,21,21),(w1@C).reshape(B,4,21,21),(w2@C).reshape(B,4,4,21,21)
