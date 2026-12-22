"""Certificate with program C: the equations of appendix B of arXiv:2201.04152 as polynomials over Q in the unknowns of the paper; dimension of their span; Krawczyk test on a basis.
Every residual is a rational combination of the basis (exact), so an exact zero of the basis is an exact zero of ALL equations."""
import sys
from flint import fmpq,fmpq_mat,arb,arb_mat,ctx as fc,fmpq_mpoly_ctx,Ordering
from equations_c import *
from points import *
fc.prec=256
class P:                      # thin wrapper: exact division by integers
    __slots__='p'
    def __init__(s,p): s.p=p
    def _o(s,o): return o.p if isinstance(o,P) else fmpq(o) if isinstance(o,int) else fmpq(*o.as_integer_ratio()) if isinstance(o,float) else o
    def __add__(s,o): return P(s.p+s._o(o))
    __radd__=__add__
    def __neg__(s): return P(-s.p)
    def __sub__(s,o): return P(s.p-s._o(o))
    def __rsub__(s,o): return P(s._o(o)-s.p)
    def __mul__(s,o): return P(s.p*s._o(o))
    __rmul__=__mul__
    def __truediv__(s,n): return P(s.p*fmpq(1,n))
    def __eq__(s,o): return s.p==s._o(o)
    def __ne__(s,o): return not s==o
def model(nm,names):
    C=fmpq_mpoly_ctx.get(names,Ordering.lex); g={n:P(x) for n,x in zip(names,C.gens())}; v=lambda *a:[g[n] for n in a]
    if nm=='m57':
        Pp,Q,R,b,k,ph,h1,h2,a,c,t5,t7=v(*names)
        pt=({(3,1,4):Pp,(1,4,3):R,(4,3,1):Q,(2,5,6):b,(6,2,5):k,(5,6,2):k},{(1,2,4):h1,(3,5,6):h2},{1:{(4,):ph},3:{(1,5,6):a,(2,3,4):c}},[(5,(1,2),6*t5),(7,(2,4,5,6),8*t7)])
    else:
        al,be,k1,k2,p1,p2,F0,u,vv,w,Y,W1,W2,f6,s1,s2=v(*names)
        f={(1,2,3):al,(1,4,5):be,(6,2,4):p1,(6,3,5):p2,(4,6,2):al*k1,(5,6,3):al*k2,(2,4,6):be*k2,(3,5,6):be*k1,(3,1,2):p1*k1,(2,1,3):-p2*k2,(5,1,4):p1*k2,(4,1,5):-p2*k1}
        b={(2,5):u,(3,4):vv,(1,6):w}; H=add((1,dd(b,anti(f))),(-1,{(4,5,6):s1}),(-1,{(2,3,6):s2})); bb=wedge(b,b)
        F4=add((F0/2,bb),(1,{(2,3,4,5):Y,(1,2,5,6):W1,(1,3,4,6):W2}))
        pt=(f,H,{0:{():F0},2:{q:F0*x for q,x in b.items()},4:F4,6:{(1,2,3,4,5,6):f6}},[(6,(1,2,3),7*F0*s1),(6,(1,4,5),7*F0*s2)])
    r,_=residuals(*pt,4); return C,{k:x.p for k,x in r.items() if isinstance(x,P) and x.p!=0}|{k:x for k,x in r.items() if not isinstance(x,P) and x!=0}
def span(L):
    T=[{tuple(int(q) for q in e):c for e,c in p.terms()} for p in L]; mons=sorted(set().union(*T)); ix={m:i for i,m in enumerate(mons)}; M=fmpq_mat(len(L),len(mons))
    for i,t in enumerate(T):
        for e,c in t.items(): M[i,ix[e]]=c
    return M.rank()
def ev(p,X):
    s=arb(0)
    for e,c in p.terms():
        t=arb(c)
        for i,j in enumerate(e): t=t*X[i]**int(j) if int(j) else t
        s+=t
    return s
if __name__=='__main__':
  for nm,names,fix in (('m57',N57,None),('s66',N66,'v')):
    C,R=model(nm,names); L=sorted(R.values(),key=lambda p:len(list(p.terms()))); rk=span(L); B=[]
    for p in L:
        if span(B+[p])==len(B)+1: B.append(p)
    print(nm,'non-zero residuals',len(R),'span dimension',rk,'unknowns',len(names),'fixed',fix)
    nums=M57 if nm=='m57' else S66
    X=[arb(x) if n!=fix else arb(fmpq(1029,1000)) for n,x in zip(names,nums)]; X=[x if n==fix else arb(x.mid()) for n,x in zip(names,X)]
    fr=[i for i,n in enumerate(names) if n!=fix]; n=len(fr); assert rk==len(B)==n
    D=[[p.derivative(i) for i in fr] for p in B]; J=lambda Z:arb_mat(n,n,[ev(q,Z) for row in D for q in row]); mid=lambda M:arb_mat(M.nrows(),M.ncols(),[arb(e.mid()) for e in M.entries()])
    for _ in range(9):
        d=mid(J(X)).solve(arb_mat(n,1,[ev(p,X) for p in B]))
        for a,i in enumerate(fr): X[i]=arb((X[i]-d[a,0]).mid())
    rad=arb(2)**-60; box=[x+arb(0,2.0**-60) if i in fr else x for i,x in enumerate(X)]; Yi=mid(mid(J(X)).inv()); f0=arb_mat(n,1,[ev(p,X) for p in B])
    E=arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)])-Yi*J(box); K=-(Yi*f0)+E*arb_mat(n,1,[arb(0,2.0**-60)]*n)
    ok=all(abs(K[i,0])<rad for i in range(n)); val=dict(zip(names,box))
    pos=(val['t5']>0,val['t7']>0) if nm=='m57' else (val['F0']*val['s1']>0,val['F0']*val['s2']>0)
    print('  Krawczyk in the box of radius 2^-60:',ok,'| both O-plane charges certified positive:',pos,'| largest residual of ALL equations at the centre %.1e'%max(abs(float(ev(p,X).mid())) for p in L))
    print('RESULT',nm,'certified zero:',ok,', both charges positive:',all(pos))
