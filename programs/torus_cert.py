"""Certified de Sitter solution: O4-planes along e4, D6-branes along e1 e2 e3 (t<0).  usage: torus_cert.py A|B
Algebra [e1,e5]=al e4, [e4,e5]=nu e1+c e2.  24 unknowns (torus_point.txt; T=-t6), H_356=0.  Steps: polynomials from program A or B over Q; basis of their span;
linear syzygies; Krawczyk test on a square subsystem; the remaining equations follow from the syzygies (coefficient matrix invertible on the box)."""
import sys,flint,numpy as np
from flint import fmpq,fmpz,fmpq_mat,arb,arb_mat,ctx as fctx
import classes; from classes import *
prog=sys.argv[1]
U='al nu c k q H125 H135 H156 H235 H256 F15 F25 F35 F16 F26 F36 w F1245 F1246 F1234 F1346 F2346 t4 T'.split()
def sub(g):
    v={u:g[u] for u in U}; S={'f_415':v['al'],'f_145':v['nu'],'f_245':v['c'],'H_136':-v['c']*v['k'],'H_236':v['nu']*v['k'],'F2_13':-v['c']*v['q'],'F2_23':v['nu']*v['q'],
      'F4_1345':v['nu']*v['w'],'F4_2345':v['c']*v['w'],'t0':v['t4'],'t1':-v['T'],'Lam':v['al'].context().constant(1)}
    for u in U:
        if u[0]=='H': S['H_'+u[1:]]=v[u]
        if u[0]=='F': S['F%d_'%(len(u)-1)+u[1:]]=v[u]
    for a in classes.content([(4,(4,))]): S.setdefault(a[0]+'_'+''.join(map(str,a[1])),0)
    return S
ctx,names,g,P=system([(4,(4,))],[(4,(4,)),(6,(1,2,3))],prog,sub=sub,extra=U); gens=ctx.gens(); names=[str(x) for x in names]; iu=[names.index(u) for u in U]
val={l.split('=')[0].strip():float(l.split('=')[1]) for l in open('torus_point.txt') if '=' in l}
polys=[(k,p) for k,p in P.items()]
def terms(p): return [(tuple(int(a) for a in e),c) for e,c in p.terms()]
def span(Ps):
    mons={}; rows=[]
    for p in Ps:
        r=[]
        for e,c in terms(p): r.append((mons.setdefault(e,len(mons)),c))
        rows.append(r)
    M=fmpq_mat(len(Ps),len(mons))
    for i,r in enumerate(rows):
        for j,c in r: M[i,j]=c
    return M
polys.sort(key=lambda kp:len(terms(kp[1]))); rk=span([p for _,p in polys]).rank(); 
M=span([p for _,p in polys]).transpose(); R,_r=M.rref(); piv=[]; j=0
for i in range(_r):
    while R[i,j]==0: j+=1
    piv.append(j)
B=[polys[j] for j in piv]; print('program',prog,'nonzero residuals',len(polys),'rank of the span',rk,'unknowns',len(U)); print('  basis',[ ''.join(map(str,k)) if isinstance(k,tuple) else k for k,_ in B])
# float jacobian
def fev(p,x):
    s=0.
    for e,c in terms(p):
        t=float(c.p)/float(c.q)
        for i,a in enumerate(iu):
            if e[a]: t*=x[i]**e[a]
        s+=t
    return s
x0=np.array([val[u] for u in U],float); D=[[p.derivative(i) for i in iu] for _,p in B]
print('  float residual',max(abs(fev(p,x0)) for _,p in polys)); J=np.array([[fev(d,x0) for d in r] for r in D]); sv=np.linalg.svd(J,compute_uv=False); print('  sv',sv[:1],sv[-4:])
# linear syzygies  sum_i l_i(x) B_i = 0, l_i in span(1,x)
lin=[ctx.constant(1)]+[gens[i] for i in iu]; prods=[l*p for _,p in B for l in lin]; M=span(prods).transpose(); R,r=M.rref(); nc=len(prods); piv=[];j=0
for i in range(r):
    while R[i,j]==0: j+=1
    piv.append(j)
fre=[j for j in range(nc) if j not in set(piv)]; syz=[]
for a in fre:
    s=[ctx.constant(0)]*len(B)
    s=list(s); s[a//len(lin)]=s[a//len(lin)]+lin[a%len(lin)]
    for i,pj in enumerate(piv):
        if R[i,a]!=0: s[pj//len(lin)]=s[pj//len(lin)]-R[i,a]*lin[pj%len(lin)]
    syz.append(s)
ok=all(sum((a*p for a,(_,p) in zip(s,B)),ctx.constant(0))==0 for s in syz); print('  linear syzygies',len(syz),'verified',ok)
n=len(U); need=len(B)-n; print('  equations to be removed',need)
# choose removed equations: maximise conditioning
from itertools import combinations
Sy=np.array([[fev(a,x0) for a in s] for s in syz]) if syz else np.zeros((0,len(B)))
best=None
for rem in combinations(range(len(B)),need) if need>=0 else []:
    keep=[i for i in range(len(B)) if i not in rem]; a=np.linalg.svd(J[keep],compute_uv=False)[-1]; b=np.linalg.svd(Sy[:,list(rem)],compute_uv=False)[-1] if need else 1.
    if best is None or min(a,b)>best[0]: best=(min(a,b),rem,a,b)
print('  best split',best,'removed',[B[i][0] for i in best[1]]); rem=list(best[1]); keep=[i for i in range(len(B)) if i not in rem]
fctx.prec=300
def ev(p,X):
    s=arb(0)
    for e,c in terms(p):
        t=arb(c)
        for i,a in enumerate(iu):
            for _ in range(e[a]): t=t*X[i]
        s=s+t
    return s
X=[arb(repr(float(a))) for a in x0]; E=[B[i][1] for i in keep]; DD=[D[i] for i in keep]
JX=lambda X: arb_mat(n,n,[ev(d,X) for r in DD for d in r]); mid=lambda M: arb_mat(M.nrows(),M.ncols(),[arb(e.mid()) for e in M.entries()])
for it in range(10):
    dx=mid(JX(X)).solve(arb_mat(n,1,[ev(p,X) for p in E])); X=[arb((X[i]-dx[i,0]).mid()) for i in range(n)]
rad=arb(2)**-80; box=[x+arb(0,rad) for x in X]; Yi=mid(mid(JX(X)).inv()); f0=arb_mat(n,1,[ev(p,X) for p in E])
K=-(Yi*f0)+(arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)])-Yi*JX(box))*arb_mat(n,1,[box[i]-X[i] for i in range(n)]); good=all(abs(K[i,0])<rad for i in range(n))
red=True
if need:
    mt=[[ev(s[i],box) for i in rem] for s in syz]; import itertools
    red=False
    for rows in combinations(range(len(syz)),need):
        if abs(np.linalg.det(Sy[np.ix_(rows,rem)]))>1e-6:
            d=arb_mat(need,need,[mt[a][b] for a in rows for b in range(need)]).det(); red=not d.contains(0); print('  determinant of the syzygy block on the box',d.str(8)); 
            if red: break
print('  Krawczyk',good,'radius 2^-80; all other equations follow:',red,'; residual of ALL polynomials at the centre %.1e'%max(abs(float(ev(p,X).mid())) for _,p in polys))
for u,x in zip(U,X): print('   %s = %s'%(u,x.str(20,radius=False)))
print('RESULT O4/D6, program',prog,'certified zero:',bool(good and red and ok),'| t4>0:',bool(box[U.index('t4')]>0),'| D6 charge negative:',bool(box[U.index('T')]>0))
