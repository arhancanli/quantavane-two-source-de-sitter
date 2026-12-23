"""The tachyon of the O6/D6 solution (Section 3 of the paper).  Second variation of the four-dimensional potential V along the scalings e^a -> exp(y_a) e^a with y1=y2, y4=y5
and a shift d of the four-dimensional dilaton, as polynomials in the unknowns of cert6.py.  Kinetic energy d^2 + sum y_a^2/2, so mass^2 <= V''(u,u)/(2 d^2 + sum y_a^2).
1. exact: V - Lam and the five first derivatives are combinations of the nine equations.  2. ball arithmetic: the quotient in one printed direction at r = -1/2."""
from cert6 import *
def terms():
    L=[]; e=lambda *i:tuple(sum(1 for x in i if x==j) for j in range(1,7)); add_=lambda c,v,p:L.append((c,[fmpq(x) for x in v],p))
    fd={}
    for (a,b,c),v in f.items(): fd[(a,b,c)]=v; fd[(a,c,b)]=-v
    for (a,b,c),v in fd.items():
        vec=[2*(a==j)-2*(b==j)-2*(c==j) for j in range(1,7)]; add_(v*v*fmpq(1,4)*fmpq(1,2),vec,2)      # +1/4 f^2
        w=fd.get((b,a,c))
        if w is not None: add_(v*w*fmpq(1,2)*fmpq(1,2),[-2*(c==j) for j in range(1,7)],2)                # +1/2 f^a_bc f^b_ac
    for K_,v in H.items(): add_(v*v*fmpq(1,4),[-2*(j in K_) for j in range(1,7)],2)
    add_(F*F*fmpq(1,4),[1]*6,4)
    for K_,v in F2.items(): add_(v*v*fmpq(1,4),[1-2*(j in K_) for j in range(1,7)],4)
    for tI,par in ((t,(1,2,3)),(-T,(3,4,5))): add_(-tI*fmpq(1,2),[fmpq(1,2) if j in par else fmpq(-1,2) for j in range(1,7)],3)
    out=[]
    for c,v,p in L: out.append((c,[v[0]+v[1],v[2],v[3]+v[4],v[5],fmpq(p)]))
    return out
TM=terms(); zero=one*0
V0=sum((c for c,_ in TM),zero); GR=[sum((c*v[a] for c,v in TM),zero) for a in range(5)]; HS=[[sum((c*v[a]*v[b] for c,v in TM),zero) for b in range(5)] for a in range(5)]; KD=[2,1,2,1,2]
DIR=[fmpq(-75,1000),fmpq(194,1000),fmpq(-274,1000),fmpq(-247,1000),fmpq(1)]      # y1=y2, y3, y4=y5, y6, d
if __name__=='__main__':
    P=list(PR.values()); ex=rank(P+[V0-1]+GR)==rank(P)==9; fctx.prec=200
    ok,box,X,K=kraw(point(),arb(fmpq(-1,2)),rad=arb(2)**-100)
    q=sum((HS[a][b]*DIR[a]*DIR[b] for a in range(5) for b in range(5)),zero); R=ev(q,box)/arb(sum(KD[a]*DIR[a]**2 for a in range(5)))
    import numpy as np
    M=np.array([[float(ev(HS[a][b],box).mid()) for b in range(5)] for a in range(5)]); sK=np.sqrt(np.array(KD,float))
    print('floating point: V\'\' in the five fields, divided by the kinetic matrix, eigenvalues',np.round(np.linalg.eigvalsh(M/sK[:,None]/sK),4))
    print('ball arithmetic: quotient in the printed direction',R.str(15))
    print('RESULT V=Lam and zero gradient follow from the nine equations (exact): %s | mass^2 below -3.95 Lam at r=-1/2: %s'%(ex,bool(ok and R<arb(-395)/100)))
