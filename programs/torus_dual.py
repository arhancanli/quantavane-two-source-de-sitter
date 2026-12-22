"""T-duals of the O4+D6 solution: along e3 (O5 along 34 + D5 along 12) and along e6 (O5 along 46 + D7 along 1236).
exact: every residual of program A (or B) for the dual fields lies in the Q-span of the residuals of the O4+D6 system.  usage: torus_dual.py A|B"""
import sys, itertools as it, flint
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering
import equations_a as EA, equations_b as EB
U='al nu c k q H125 H135 H156 H235 H256 H356 F15 F25 F35 F16 F26 F36 w F1245 F1246 F1234 F1346 F2346 t4 T'.split()
def fields(v):
    al,nu,c,k,q,w=(v[a] for a in 'al nu c k q w'.split())
    f={(4,1,5):al,(1,4,5):nu,(2,4,5):c}; H={(1,3,6):-c*k,(2,3,6):nu*k}; F2={(1,3):-c*q,(2,3):nu*q}; F4={(1,3,4,5):nu*w,(2,3,4,5):c*w}
    for u in U:
        t=tuple(int(a) for a in u[1:]) if u[1:].isdigit() else None
        if u[0]=='H': H[t]=v[u]
        elif t and len(t)==2: F2[t]=v[u]
        elif t and len(t)==4: F4[t]=v[u]
    return f,H,{0:{():0*al},2:F2,4:F4}
def iota(a,A): return {tuple(x for x in k if x!=a):(-1)**k.index(a)*v for k,v in A.items() if a in k}
def no(a,A): return {k:v for k,v in A.items() if a not in k}
def dual(z,f,H,F,sg):
    sf,s1,s2=sg; f2=dict(f)
    for (b,c_),v in iota(z,H).items(): f2[(z,b,c_)]=sf*v
    G={}
    for q in (1,3,5):
        r={}
        for k,v in iota(z,F.get(q+1,{})).items(): r[k]=r.get(k,0)+s1*v
        for k,v in no(z,F.get(q-1,{})).items():
            s,m=EA.srt((z,)+k); r[m]=r.get(m,0)+s*s2*v*(-1)**0
        G[q]={k:v for k,v in r.items() if k}
    return f2,no(z,H),G
SRC={0:[(4,(4,)),(6,(1,2,3))],3:[(5,(3,4)),(5,(1,2))],6:[(5,(4,6)),(7,(1,2,3,6))]}
def resid(M,f,H,F,z,ts,Lam,one,half,sb):
    src=[(p,{(i,i):one for i in D},'s',t) for (p,D),t in zip(SRC[z],ts)]; out=M.residuals(6,4,f,Lam,H,F,src,half)
    for (p,D),t,s in zip(SRC[z],ts,sb):
        k=('BI',)+tuple(i for i in range(1,7) if i not in D); out[k]=out.get(k,0)-s*t
    return out
def point():
    v={l.split('=')[0].strip():float(l.split('=')[1]) for l in open('torus_point.txt') if '=' in l}; v['H356']=0.; return v
if __name__=='__main__':
    v=point(); f,H,F=fields(v); sol={}
    print('O4/D6 float residual',max(abs(x) for x in resid(EA,f,H,F,0,(v['t4'],-v['T']),1.,1.,.5,(1,1)).values()))
    for z in (3,6):
        for sg in it.product((1,-1),repeat=3):
            d=dual(z,f,H,F,sg)
            for sb in it.product((1,-1),repeat=2):
                r=max(abs(x) for x in resid(EA,*d,z,(v['t4'],-v['T']),1.,1.,.5,sb).values())
                if r<1e-9 and z not in sol: sol[z]=(sg,sb); print('dual along e%d: signs'%z,sg,sb,'float residual %.1e'%r)
    M=EA if sys.argv[1]=='A' else EB
    ctx=fmpq_mpoly_ctx.get(U,Ordering.degrevlex); g=dict(zip(U,ctx.gens())); one=ctx.constant(1); h=one*fmpq(1,2); f,H,F=fields(g)
    base=[p for p in resid(M,f,H,F,0,(g['t4'],-g['T']),one,one,h,(1,1)).values() if p!=0]
    def rank(Ps):
        mons={}; rows=[[(mons.setdefault(tuple(int(a) for a in e),len(mons)),c) for e,c in p.terms()] for p in Ps]; A=fmpq_mat(len(Ps),len(mons))
        for i,r in enumerate(rows):
            for j,c in r: A[i,j]=c
        return A.rank()
    r0=rank(base); allok=True
    for z in sol:
        d=dual(z,f,H,F,sol[z][0]); D=[p for p in resid(M,*d,z,(g['t4'],-g['T']),one,one,h,sol[z][1]).values() if not (type(p) is int) and p!=0]
        print('dual along e%d, program %s: residuals %d, rank of the O4/D6 system %d, rank with the dual system added %d, dual alone %d -> equivalent: %s'%(z,sys.argv[1],len(D),r0,rank(base+D),rank(D),r0==rank(base+D)==rank(D)))
        allok=allok and r0==rank(base+D)==rank(D)
    print('RESULT program %s, both dual systems equivalent to the O4/D6 system: %s'%(sys.argv[1],allok and len(sol)==2))
