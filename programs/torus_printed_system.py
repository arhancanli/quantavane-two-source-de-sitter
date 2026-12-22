"""The 24 printed equations of the O4/D6 solution (torus_hand_check.py) as a system for the 24 numbers.
1. Exact, over Q: they and the residuals of program A (then B) span the same space of polynomials, once the equation 'Einstein 15 and 25', X=0, is replaced by c*X=0 and nu*X=0.
2. Krawczyk (interval Newton) test in 300-bit ball arithmetic: exactly one zero in the box of radius 2^-80 around the centre."""
import flint
from flint import fmpq_mpoly_ctx,Ordering,fmpq_mat,arb,arb_mat,ctx
import torus_hand_check as T, torus_dual as DU, equations_a as EA, equations_b as EB
ctx.prec=300; U=[a.split('=')[0] for a in T.NUM.split()]; n=len(U)
R=fmpq_mpoly_ctx.get(U,Ordering.degrevlex); g=dict(zip(U,R.gens())); one=R.constant(1); v=dict(g)
for m,s in T.DEFS: v[m]=eval(s,{},v)
P=[(m,one*eval(l,{},v)-one*eval(r,{},v)) for m,l,r in T.EQ]
def rank(Ps):
    mons={}; rows=[[(mons.setdefault(tuple(int(a) for a in e),len(mons)),c) for e,c in p.terms()] for p in Ps]; A=fmpq_mat(len(Ps),len(mons))
    for i,r in enumerate(rows):
        for j,c in r: A[i,j]=c
    return A.rank()
w=dict(g); w['T']=-g['t6']; w['H356']=0*one; f,H,F=DU.fields(w); f,H=({k:x for k,x in A.items() if x!=0} for A in (f,H)); ex=[]
pr=[p for m,p in P if m!='Einstein 15 and 25']+[g[a]*p for m,p in P if m=='Einstein 15 and 25' for a in ('c','nu')]
for nm,M in (('A',EA),('B',EB)):
    base=[one*p for p in DU.resid(M,f,H,F,0,(g['t4'],g['t6']),one,one,one*flint.fmpq(1,2),(1,1)).values() if not isinstance(p,int) and p!=0]
    r=(rank(base),rank(pr),rank(base+pr)); ex.append(r[0]==r[1]==r[2]); print('program',nm,'residuals',len(base),'ranks: residuals %d, printed equations %d, together %d'%r)
def ev(p,X):
    s=arb(0)
    for e,c in p.terms():
        t=arb(c)
        for i,a in enumerate(e):
            for _ in range(int(a)): t=t*X[i]
        s=s+t
    return s
E=[p for _,p in P]; D=[[p.derivative(i) for i in range(n)] for p in E]; X=[arb(a.split('=')[1]) for a in T.NUM.split()]
JX=lambda X:arb_mat(n,n,[ev(d,X) for r in D for d in r]); mid=lambda M:arb_mat(M.nrows(),M.ncols(),[arb(e.mid()) for e in M.entries()])
for it in range(8):
    dx=mid(JX(X)).solve(arb_mat(n,1,[ev(p,X) for p in E])); X=[arb((X[i]-dx[i,0]).mid()) for i in range(n)]
rad=arb(2)**-80; box=[x+arb(0,rad) for x in X]; Y=mid(mid(JX(X)).inv()); J=Y*JX(box); f0=Y*arb_mat(n,1,[ev(p,X) for p in E])
K=[-f0[i,0]+sum(((1 if i==j else 0)-J[i,j])*arb(0,rad) for j in range(n)) for i in range(n)]; ok=all(abs(k)<rad for k in K)
sg=bool(box[U.index('t4')]>0) and bool(box[U.index('t6')]<0) and not box[U.index('c')].contains(0) and not box[U.index('nu')].contains(0)
print('shift of the printed numbers by Newton iteration %.1e'%max(abs(float((x-arb(a.split('=')[1])).mid())) for x,a in zip(X,T.NUM.split())))
print('RESULT same span as programs A and B:',all(ex),'| certified zero of the 24 printed equations:',ok,'| t4>0>t6, c and nu not zero in the box:',sg)
