#!/usr/bin/env python3
"""One choice x for the cyclic law n=2k+1. Looks for a certificate with SSA, monogamy (all 4-block partitions) and all n+1 instances Q_j, plus instances
of the same law on coarser cyclic groupings are NOT included. feasible = this choice passes; infeasible = undecided with these rows.
usage: cyc_one.py k bits   (bits = x_0 x_1 ... , 1 = b joins I_i)"""
import sys,time,itertools,json
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
t0=time.time(); k=int(sys.argv[1]); x=[int(c) for c in sys.argv[2]]; n=2*k+1; assert len(x)==n; N=n+2; full=(1<<N)-1; b=n; O=n+1   # purifier last
can=lambda m:full^m if m>>O&1 else m
arc=lambda i,l:sum(1<<((i+t)%n) for t in range(l))
cols=[];names=[]
def col(terms,name):
    d={}
    for m,c in terms:
        m=can(m)
        if m: d[m]=d.get(m,0)+c
    d={a:c for a,c in d.items() if c}
    if d: cols.append(d); names.append(name)
B=1<<b; I=[arc(i,k+1) for i in range(n)]; R=[arc(i+1,k) for i in range(n)]; T=(1<<n)-1
for j in range(n+1): col([(m|(B if j<n and m>>j&1 else 0),1) for m in I]+[(m|(B if j<n and m>>j&1 else 0),-1) for m in R]+[(T|(B if j<n else 0),-1)],'Q%d'%j)
seen=set()
for i,j in itertools.combinations(range(N),2):
    rest=[a for a in range(N) if a not in(i,j)]
    for r in range(1<<len(rest)):
        K=sum(1<<rest[t] for t in range(len(rest)) if r>>t&1); tag=frozenset((can(K|1<<i),can(K|1<<j)))
        if tag in seen: continue
        seen.add(tag); col([(K|1<<i,1),(K|1<<j,1),(K|1<<i|1<<j,-1),(K,-1)],'SSA %d %d %d'%(i,j,K))
def parts(N,m,pre=(),mx=0):
    if len(pre)==N:
        if mx==m: yield pre
        return
    if mx+N-len(pre)<m: return
    for a in range(min(mx+1,m)): yield from parts(N,m,pre+(a,),max(mx,a+1))
for g in parts(N,4):
    P=[sum(1<<a for a in range(N) if g[a]==q) for q in range(4)]
    col([(P[0]|P[1],1),(P[0]|P[2],1),(P[1]|P[2],1)]+[(p,-1) for p in P],'MMI '+''.join(map(str,g)))
nS=(1<<(N-1))-1; J=R+[T]; nr=len(J); ri=[];ci=[];da=[]
for c,d in enumerate(cols):
    for m,v in d.items(): ri.append(m-1);ci.append(c);da.append(v)
nc=len(cols); rhs=np.zeros(nS+nr); rhs[nS:]=1
for r,m in enumerate(J):
    for e in(0,1): ri+=[can(m|e*B)-1,nS+r]; ci+=[nc+2*r+e]*2; da+=[1,1]
for m,e in zip(I,x): rhs[can(m|e*B)-1]+=1
A=csc_matrix((da,(ri,ci)),shape=(nS+nr,nc+2*nr),dtype=float); print('START n',n,'x',sys.argv[2],'columns',nc,'%.1fs'%(time.time()-t0),flush=True)
s=linprog(np.r_[np.ones(nc),np.zeros(2*nr)],A_eq=A,b_eq=rhs,bounds=(0,None),method='highs'); msg='status %d'%s.status
if s.x is not None:
    for D in(1,2,3,4,6,12,60,840):
        y=[F(int(round(v*D)),D) for v in s.x]; d={}
        for v,c in zip(y,cols):
            if v:
                for m,w in c.items(): d[m]=d.get(m,0)+w*v
        for r,m in enumerate(J):
            for e in(0,1): u=can(m|e*B); d[u]=d.get(u,0)+y[nc+2*r+e]
        for m,e in zip(I,x): u=can(m|e*B); d[u]=d.get(u,0)-1
        if not any(d.values()) and min(y)>=0 and all(y[nc+2*r]+y[nc+2*r+1]==1 for r in range(nr)):
            msg='CERTIFIED exact, denominator %d'%D; o={'k':k,'x':x,'y':[[names[i],str(v)] for i,v in enumerate(y[:nc]) if v],'z':[[str(y[nc+2*r]),str(y[nc+2*r+1])] for r in range(nr)]}
            json.dump(o,open('one_%d_%s.json'%(n,sys.argv[2]),'w')); print(o['y'],o['z']); break
    else: msg='feasible, not rounded'
print('RESULT n',n,'x',sys.argv[2],msg,'(infeasible = undecided with these rows)' if s.x is None else '','%.1fs'%(time.time()-t0))
