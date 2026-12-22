"""Second existence test for the O4/D6 solution: polynomials over Q from torus_second_equations.py, rank, linear syzygies (found mod p, verified over Q), Krawczyk."""
import random
from flint import arb,arb_mat,ctx,fmpq,fmpz,fmpq_mat,nmod,nmod_mat,fmpq_mpoly_ctx,Ordering
from torus_second_equations import equations
from torus_second_points import A_,N
ctx.prec=300
C=fmpq_mpoly_ctx.get(N,Ordering.degrevlex); g=list(C.gens()); one=C.constant(1); n=len(N)
E,R4,Rs=equations(*A_(g),'A'); E['norm',()]=R4-4
P={k:p*one for k,p in E.items() if p!=0}; keys=sorted(P); print('nonzero residual components',len(keys),'(incl. the unit equation R4=4)')
T=lambda p:[(tuple(int(a) for a in e),c) for e,c in p.terms()]
mons={}; rows=[]
for k in keys: rows.append([(mons.setdefault(e,len(mons)),c) for e,c in T(P[k])])
def rank(idx):
    M=fmpq_mat(len(idx),len(mons))
    for i,j in enumerate(idx):
        for m,c in rows[j]: M[i,m]=c
    return M.rank()
order=sorted(range(len(keys)),key=lambda j:(len(rows[j]),j)); B=[]
for j in order:
    if rank(B+[j])==len(B)+1: B.append(j)
print('rank of the span',len(B),'dependent components',[keys[j] for j in order if j not in B])
# syzygies sum_i l_i(x) P_i = 0, l_i affine: unknown coefficients (i,s), s=0..n
p=(1<<61)-1; m=len(B); random.seed(5); nc=m*(n+1); npt=nc+60; ent=[]
TB=[[( [(i,a) for i,a in enumerate(e) if a], int(c.p)*pow(int(c.q),-1,p)%p) for e,c in T(P[keys[j]])] for j in B]
for _ in range(npt):
    x=[random.randrange(p) for _ in N]; r=[]
    for t in TB:
        s=0
        for e,c in t:
            for i,a in e:
                for _ in range(a): c=c*x[i]%p
            s+=c
        s%=p; r.append(s); r.extend(s*xi%p for xi in x)
    ent.extend(r)
M=nmod_mat(npt,nc,ent,p); R,r=M.rref(); print('affine syzygies (mod p):',nc-r)
piv=[];j=0
for i in range(r):
    while int(R[i,j])==0: j+=1
    piv.append(j)
free=[j for j in range(nc) if j not in set(piv)]
def rat(a):
    a%=p; r0,r1,s0,s1=p,a,0,1
    while r1*r1*2>p: q=r0//r1; r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
    return fmpq(r1,s1) if s1>0 else fmpq(-r1,-s1)
lin=[one]+g; syz=[]
for a in free:
    s=[0*one]*m; s[a//(n+1)]=lin[a%(n+1)]
    for i,pj in enumerate(piv):
        v=int(R[i,a])
        if v: s[pj//(n+1)]=s[pj//(n+1)]-lin[pj%(n+1)]*rat(v)
    tot=0*one
    for l,j in zip(s,B): tot=tot+l*P[keys[j]]
    syz.append(s); print('  exact over Q:',tot==0,'; terms:',{str(keys[j]):str(l) for l,j in zip(s,B) if l!=0})
def ev(q,X):
    s=arb(0)
    for e,c in T(q):
        t=arb(c)
        for i,a in enumerate(e):
            for _ in range(a): t=t*X[i]
        s=s+t
    return s
X=[arb(l.split('=')[1].strip()).mid() for l in open('torus_point60.txt') if '=' in l]
s=syz[0]; mid=lambda M:arb_mat([[y.mid() for y in r] for r in M.tolist()])
D=[[P[keys[j]].derivative(i) for i in range(n)] for j in B]
box=[x+arb(0,arb(2)**-60) for x in X]; good=[]
for cand in sorted(range(m),key=lambda i:-abs(float(ev(s[i],X).mid())))[:2]:
    l=ev(s[cand],box); keep=[i for i in range(m) if i!=cand]
    JX=lambda Y:arb_mat([[ev(D[i][k],Y) for k in range(n)] for i in keep]); Y0=X[:]
    for it in range(4):
        dx=mid(JX(Y0)).solve(arb_mat(n,1,[ev(P[keys[B[i]]],Y0).mid() for i in keep])); Y0=[(Y0[k]-dx[k,0]).mid() for k in range(n)]
    bx=[y+arb(0,arb(2)**-60) for y in Y0]; Ci=mid(mid(JX(Y0)).inv()); A=Ci*JX(bx); f0=Ci*arb_mat(n,1,[ev(P[keys[B[i]]],Y0) for i in keep])
    K=[-f0[i,0]+sum(((1 if i==k else 0)-A[i,k])*arb(0,arb(2)**-60) for k in range(n)) for i in range(n)]
    nrmC=max(float(sum(abs(Ci[i,k]) for k in range(n)).mid()) for i in range(n))
    print('removed',keys[B[cand]],'factor on box',l.str(12),'contains 0:',l.contains(0),'| Krawczyk K(box) in int(box):',all(abs(k)<arb(2)**-60 for k in K),'max|K-centre|/radius %.1e'%max(float((abs(k)*arb(2)**60).upper()) for k in K),'|inverse Jacobian| %.2g'%nrmC,'t4>0',bool(bx[N.index('t4')]>0),'t6<0',bool(bx[N.index('T')]>0))
    good.append(not l.contains(0) and all(abs(k)<arb(2)**-60 for k in K) and bool(bx[N.index('t4')]>0) and bool(bx[N.index('T')]>0))
    print('   residual of ALL components at the centre %.1e'%max(abs(float(ev(q,Y0).mid())) for q in P.values()))
print('RESULT rank',len(B),'syzygies',len(syz),'| certified zero, t4>0>t6, with either Einstein component removed:',good==[True,True])
