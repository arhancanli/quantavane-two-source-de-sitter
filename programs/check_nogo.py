"""Exact identities for the no-go proofs in the classes s55 (two O5 sets) and m46 (O4 and O6 set).  usage: check_nogo.py A|B"""
import sys
from flint import fmpq,fmpq_mat
from classes import *
prog=sys.argv[1]; H2=fmpq(1,2); okc=bad=0
def rk(Ps):
    mons=sorted({tuple(map(int,e)) for p in Ps for e,_ in p.terms()}); ix={e:i for i,e in enumerate(mons)}
    if not mons: return 0
    M=fmpq_mat(len(Ps),len(mons))
    for r,p in enumerate(Ps):
        for e,c in p.terms(): M[r,ix[tuple(map(int,e))]]=c
    return M.rank()
_c={}
def inspan(p,Ps):
    if p==0: return True
    if type(p) is list: Ps=[q for q in Ps if q!=0]; p=[q for q in p if not type(q) is int and q!=0]
    else:
        # only polynomials sharing monomials can matter when Ps is long: keep the connected component of the monomials of p
        mon=lambda x:{tuple(map(int,e)) for e,_ in x.terms()}
        key=id(Ps); 
        if key not in _c or _c[key][0] is not Ps: _c.clear(); _c[key]=(Ps,[(q,mon(q)) for q in Ps if q!=0])
        S=mon(p); L=list(_c[key][1]); Ps=[]; ch=True
        while ch:
            ch=False; R=[]
            for q,m in L:
                if m&S: S|=m; Ps.append(q); ch=True
                else: R.append((q,m))
            L=R
        p=[p]
    return rk(Ps+p)==rk(Ps)
def T(name,c):
    global okc,bad
    if c: okc+=1
    else: bad+=1
    if not c: print('  FAILED',name)
def D(P,*k): return P.get(k,None) if len(k)>1 else P.get(k[0])
def sq(xs): 
    s=0
    for x in xs: s=s+x*x
    return s
# ---- s55: O5 along 12 and 34, F1 = phi e5 (rotation of e5,e6; F1 not 0 since |F1|^2>=4 Lam)
O,S0=CL['s55']; C=content(O); nm=lambda v:v[0]+'_'+''.join(map(str,v[1]))
def s55(extra):  # extra: g -> dict of substitutions
    def sub(g):
        d={'F1_6':0}; d.update(extra(g)); return d
    c,n,g,P=system(O,S0,prog,sub=sub); return g,P
g,P=s55(lambda g:{}); L1,L2=P['L1'],P['L2']; Lam=g['Lam']; ph=g['F1_5']
Hs=[g[nm(v)] for v in C if v[0]=='H']; F3=[g[nm(v)] for v in C if v[0]=='F3']; F5=[g[nm(v)] for v in C if v[0]=='F5']
T('trace pair',inspan(ph*ph-4*Lam-sq(Hs)-sq(F5),[L1,L2])); T('t sum',inspan(g['t0']+g['t1']-8*Lam-sq(Hs)-sq(F3)-2*sq(F5),[L1,L2]))
allP=list(P.values())
for i in (1,2):
    for j in (3,4): T('dF1',inspan(ph*g['f_5%d%d'%(i,j)],allP))
P0={'f_5%d%d'%(i,j):0 for i in (1,2) for j in (3,4)}
g,P=s55(lambda g:P0); allP=list(P.values()); p=lambda i,j:g['f_6%d%d'%(i,j)]; q=lambda i,j:g['f_%d%d6'%(j,i)]; r=lambda i,j:g['f_%d%d6'%(i,j)]
for j in (3,4):
    for l in (3,4): T('Jac pq',inspan(p(1,j)*q(2,l)-p(2,j)*q(1,l),allP))
for i in (1,2):
    for k in (1,2): T('Jac pr',inspan(p(i,3)*r(k,4)-p(i,4)*r(k,3),allP))
# case p=0: trace over the abelian ideal e1..e4
P1=dict(P0); P1.update({'f_6%d%d'%(i,j):0 for i in (1,2) for j in (3,4)})
g,P=s55(lambda g:P1); Lam=g['Lam']; T('p=0 trace',inspan(sum(P[('E',i,i)] for i in (1,2,3,4))-4*Lam,[P['L1'],P['L2']]))
# case rank 2: q=r=0
P2=dict(P0); P2.update({'f_%d%d6'%(a,b):0 for a,b in ((1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(4,1),(4,2))})
g,P=s55(lambda g:P2); p=lambda i,j:g['f_6%d%d'%(i,j)]; rest=[g[nm(v)] for v in C if v[0] in('H','F3','F5') and 6 not in v[1]]
T('rank 2 Ric(e6)',inspan(P[('E',6,6)]-H2*sq([p(1,3),p(1,4),p(2,3),p(2,4)])-3*g['Lam']-H2*sq(rest)-H2*sq([g[nm(v)] for v in C if v[0]=='F5'])-0*g['Lam'] - (H2*sq([g[nm(v)] for v in C if v[0]=='F5' and 6 not in v[1]])*0),[P['L1'],P['L2']]))
# case rank 1: p = pi e1 x e3; q=(q1,q2;0,0), r=(r1,0;r2,0)
P3=dict(P0); P3.update({'f_614':0,'f_623':0,'f_624':0,'f_326':0,'f_426':0,'f_146':0,'f_246':0})
g,P=s55(lambda g:P3); allP=list(P.values()); pi=g['f_613']
T('Q1 lower left',inspan(pi*g['f_325'],allP)); T('R1 upper right',inspan(pi*g['f_145'],allP)); T('BI 1234',inspan(pi*g['F3_246'],[P[('BI',1,2,3,4)]]))
P4=dict(P3); P4.update({'f_325':0,'f_145':0,'F3_246':0})
g,P=s55(lambda g:P4); s=g['F3_245']; Lam=g['Lam']; W=[g[nm(v)] for v in C if v[0] in('H','F5')]
U=[g['f_235'],g['f_236'],g['f_415'],g['f_416'],g['F3_135'],g['F3_136']]
T('pair Einstein',inspan(2*(P[('E',2,2)]+P[('E',4,4)])-(sq(U)+4*Lam-s*s),[P['L1'],P['L2']]))
T('phi^2',inspan(g['F1_5']**2-4*Lam-sq(W),[P['L1'],P['L2']]))
eH=P[('eH',2,4)]; h=lambda k:g['H_'+k]; import itertools
cand=[(g['f_235'],h('345')),(g['f_236'],h('346')),(g['f_415'],h('125')),(g['f_416'],h('126')),(g['F3_135'],g['F5_12345']),(g['F3_136'],g['F5_12346'])]
okk=False
for sg in itertools.product((1,-1),repeat=6):
    x=sum((a*u*w for a,(u,w) in zip(sg,cand)),0*Lam)
    if eH in (g['F1_5']*s+x,-g['F1_5']*s+x): okk=True
T('H equation',okk)
print('s55 part done',okc,bad)
# ---- m46: O4 along 4, O6 along 123
O6,S6=CL['m46']; C6=content(O6)
def m46(ex): 
    c,n,g,P=system(O6,S6,prog,sub=ex); return g,P
nf=['f_%d4%d'%(a,b) for a in (1,2,3) for b in (5,6)]+['f_%d%d4'%(a,b) if a>3 and b<4 else '' for a in (5,6) for b in (1,2,3)]
fn=[nm(v) for v in C6 if v[0]=='f']; Af=[x for x in fn if x[2]=='4']; Nf=[x for x in fn if x[2]!='4']
g,P=m46(lambda g:{x:0 for x in Af}); Lam=g['Lam']; F4=[g[nm(v)] for v in C6 if v[0]=='F4']
tr=sum(P[('E',i,i)] for i in (1,2,3,5,6)); T('A=0 trace',inspan(tr-8*Lam-sq(F4),[P['L1'],P['L2']]))
g,P=m46(lambda g:{x:0 for x in Nf}); T('N=0 gives t6=0',inspan(g['t1'],[P[('BI',4,5,6)]]) )
g,P=m46(lambda g:{}); Lam=g['Lam']; Hh=[g[nm(v)] for v in C6 if v[0]=='H']; F4=[g[nm(v)] for v in C6 if v[0]=='F4']; F2=[g[nm(v)] for v in C6 if v[0]=='F2']
T('t4',inspan(g['t0']-6*Lam-sq(Hh)-sq(F4),[P['L1'],P['L2']])); T('t6',inspan(g['t1']+2*Lam+sq(Hh)-sq(F2),[P['L1'],P['L2']]))
# T-duality along a central direction e1 (in O6, not in [g,g]) to s55 with O5 along {1,4},{2,3}
cen={x:0 for x in fn if '1' in x[2:]}; g,P=m46(lambda g:cen); src=list(P.values()); Md=EA if prog=='A' else EB; one=g['Lam'].context().constant(1); best=None
for s1 in (1,-1):
  for s2 in (1,-1):
    f={};H={};Fd={1:{},3:{},5:{}}
    for v in C6:
        n_=nm(v); x=0 if n_ in cen else g[n_]; k=v[1]
        if type(x) is int: continue
        if v[0]=='f': f[k]=x
        elif v[0]=='H':
            if 1 in k: f[(1,)+k[1:]]=s1*x
            else: H[k]=x
        else:
            q=int(v[0][1])
            if 1 in k: Fd[q-1][k[1:]]=x
            else: Fd[q+1][(1,)+k]=s2*x
    o=Md.residuals(6,4,f,g['Lam'],H,Fd,[(5,{(1,1):one,(4,4):one},'',g['t0']),(5,{(2,2):one,(3,3):one},'',g['t1'])],one*H2)
    for e1 in (1,-1):
      for e2 in (1,-1):
        oo=dict(o); oo[('BI',2,3,5,6)]=o.get(('BI',2,3,5,6),0)-e1*g['t0']; oo[('BI',1,4,5,6)]=o.get(('BI',1,4,5,6),0)-e2*g['t1']
        vals=[v for v in oo.values() if not type(v) is int and v!=0]; nb=0 if inspan(vals,src) else 1
        if best is None or nb<best[0]: best=(nb,len(vals),s1,s2,e1,e2)
print('  T-duality m46 -> s55: equations not implied, total, signs',best); T('T-duality',best[0]==0)
print('RESULT program',prog,'ok',okc,'bad',bad)
