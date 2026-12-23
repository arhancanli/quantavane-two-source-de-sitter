"""Exact table of the second derivatives of the potential V on its 33 scalars, for all field values of the normal form, computed with the potential of o4d6_lib.py (exact over Q, by polarisation):
V''(X_i,X_j) = sum_kl W[i,j,k,l] x_k x_l + aT[i,j] T + at[i,j] t4.  Used by first.py."""
import sys,os; from itertools import combinations
import numpy as np
sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from flint import fmpq,fmpq_mpoly_ctx,Ordering
import o4d6_lib as L
def scalars():
    """(X, kinetic number): dilaton, 6 + 10 metric moduli, 5 components of B, C_4, 10 components C_ijk"""
    O=(1,2,3,5,6); s=lambda t:''.join(map(str,t)); F=[((1,{},{},{}),2)]+[((0,L.sym({s((i,i)):1}),{},{}),1) for i in range(1,7)]+[((0,L.sym({s(p):1}),{},{}),2) for p in combinations(O,2)]
    return F+[((0,{},L.form({s((4,i)):1}),{}),.5) for i in O]+[((0,{},{},L.form({'4':1})),.5)]+[((0,{},{},L.form({s(p):1})),.5) for p in combinations(O,3)]
def table(names):
    L.HALF=fmpq(1,2); m=len(names); R=fmpq_mpoly_ctx.get(tuple(names)+('T','t4'),Ordering.degrevlex); g=dict(zip(tuple(names)+('T','t4'),R.gens())); f,H,F2,F4,j=L.normal_form(g); P=(f,H,F2,F4,g['t4'],[(g['T'],j)]); F=scalars(); N=len(F)
    dd=[L.potential(P,X)[2] for X,_ in F]; W=np.zeros((N,N,m,m)); aT=np.zeros((N,N)); at=np.zeros((N,N)); O=0*g['T']
    for i in range(N):
        for k in range(i+1):
            if i==k: v=dd[i]
            else:
                (d1,h1,B1,C1),(d2,h2,B2,C2)=F[i][0],F[k][0]; X=(d1+d2,L.lin((1,h1),(1,h2)),L.lin((1,B1),(1,B2)),L.lin((1,C1),(1,C2))); v=(L.potential(P,X)[2]-dd[i]-dd[k])*L.HALF
            for e,c in (v+O).terms():
                ix=[q for q,n in enumerate(e) for _ in range(int(n))]; c=float(int(8*c.p)/int(c.q))/8; assert 8*c==int(8*c)      # multiples of 1/8
                if ix==[m]: aT[i,k]=aT[k,i]=c
                elif ix==[m+1]: at[i,k]=at[k,i]=c
                else: x,y=ix; assert y<m; c=c if x==y else c/2; assert 8*c==int(8*c); W[i,k,x,y]=W[k,i,x,y]=W[i,k,y,x]=W[k,i,y,x]=c
    assert abs(W).sum((0,1)).max()<1000 and abs(aT).sum()<1000 and abs(at).sum()<1000      # so the sums over directions that are multiples of 2^-18 are exact in doubles
    return W,aT,at,np.array([k for _,k in F],float)
if __name__=='__main__':
    from charts import KEY
    W,aT,at,K=table([x for n,s in KEY for x in ([n] if s==1 else [n+i for i in '123'])]); print('RESULT table: scalars %d, entries different from zero %d, largest %g, multiples of 1/8: True'%(len(K),(W!=0).sum(),abs(W).max()))
