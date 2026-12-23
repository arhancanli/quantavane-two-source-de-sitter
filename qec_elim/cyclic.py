#!/usr/bin/env python3
"""Cyclic inequalities, n = 2k+1 parties: sum_i S(A_i..A_{i+k}) >= sum_i S(A_{i+1}..A_{i+k}) + S(A_1..A_n).
Test of C1 by one-atom elimination with constraint generation over ALL instances (every partition of the n+2 atoms, every labelling, empty slots).
usage: cyclic.py k TMAX"""
import sys,time,itertools,json
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,csc_matrix,vstack,hstack
t0=time.time(); k=int(sys.argv[1]); TM=float(sys.argv[2]); n=2*k+1; N=n+2; full=(1<<N)-1; nS=(1<<(N-1))-1
can=lambda m,N:((1<<N)-1)^m if m>>(N-1)&1 else m
arc=lambda i,l:sum(1<<((i+t)%n) for t in range(l))
POS=[arc(i,k+1) for i in range(n)]; NEG=[arc(i+1,k) for i in range(n)]+[(1<<n)-1]
base=[(m,1) for m in POS]+[(m,-1) for m in NEG]              # masks over labels 0..n-1, purifier n
def norm(d): return tuple(sorted((a,b) for a,b in d.items() if b))
def push(row,f,N):
    d={}
    for m,c in row:
        u=0
        for p,q in enumerate(f):
            if m>>p&1: u|=q
        u=can(u,N)
        if u: d[u]=d.get(u,0)+c
    return norm(d)
E={n+1:{push(base,[1<<p for p in pi],n+1) for pi in itertools.permutations(range(n+1))}}
for m in range(n,3,-1):
    s=set()
    for row in E[m+1]:
        for e in range(m+1):
            f=[0 if p==e else 1<<(p-(p>e)) for p in range(m+1)]; d=push(row,f,m)
            if d: s.add(d)
    E[m]=s
print('START cyclic n',n,'orbit sizes',{m:len(s) for m,s in E.items()},'%.1fs'%(time.time()-t0),flush=True)
def parts(N,m,pre=(),mx=0):
    if len(pre)==N:
        if mx==m: yield pre
        return
    if mx+N-len(pre)<m: return
    for a in range(min(mx+1,m)): yield from parts(N,m,pre+(a,),max(mx,a+1))
EA={}
for m,s in E.items():
    T=max((len(r) for r in s),default=0); M=np.zeros((len(s),T),int); C=np.zeros((len(s),T))
    for i,r in enumerate(s):
        for j,(a,c) in enumerate(r): M[i,j]=a;C[i,j]=c
    EA[m]=(M,C)
PA=[]
for m in EA:
    for g in parts(N,m):
        P=[sum(1<<a for a in range(N) if g[a]==b) for b in range(m)]; tab=np.zeros(1<<(m-1),int)
        for s in range(1<<(m-1)): tab[s]=can(sum(P[b] for b in range(m-1) if s>>b&1),N)
        PA.append((m,tab))
print('partitions',len(PA),'instances',sum(len(EA[m][0]) for m,_ in PA),'%.1fs'%(time.time()-t0),flush=True)
def separate(S,cnt=60):
    out=[]; v=np.concatenate([[0.0],S])
    for m,tab in PA:
        M,C=EA[m]; val=(C*v[tab[M]]).sum(1); i=int(val.argmin())
        if val[i]<-1e-7: out.append((val[i],m,tab,i))
    out.sort(key=lambda z:z[0]); rows=[]
    for _,m,tab,i in out[:cnt]:
        d={}
        for a,c in zip(EA[m][0][i],EA[m][1][i]):
            if c: u=int(tab[a]); d[u]=d.get(u,0)+int(c)
        rows.append(norm(d))
    return rows,len(out)
rows=set()
for i,j in itertools.combinations(range(N),2):
    rest=[a for a in range(N) if a not in(i,j)]
    for r in range(1<<len(rest)):
        K=sum(1<<rest[t] for t in range(len(rest)) if r>>t&1)
        d={}
        for m,c in((K|1<<i,1),(K|1<<j,1),(K|1<<i|1<<j,-1),(K,-1)):
            m=can(m,N)
            if m: d[m]=d.get(m,0)+c
        if norm(d): rows.add(norm(d))
b=N-2                                                      # free atom; parties 0..n-1, purifier N-1
idf=lambda j:[(1<<p)|((1<<b) if p==j else 0) for p in range(n)]+[(1<<(N-1))|((1<<b) if j==n else 0)]
for j in range(n+1): rows.add(push(base,idf(j),N))
up=lambda m,e:can(m|(e<<b),N); nr=len(NEG)
def lp(x,rows):
    L=list(rows); ri=[];ci=[];da=[]
    for i,r in enumerate(L):
        for m,c in r: ri.append(i);ci.append(m-1);da.append(-c)
    A=csr_matrix((da,(ri,ci)),shape=(len(L),nS+nr)); X=np.zeros((2*nr,nS+nr)); c=np.zeros(nS+nr)
    for r,m in enumerate(NEG):
        c[nS+r]-=1
        for e in(0,1): X[2*r+e,nS+r]=1; X[2*r+e,up(m,e)-1]-=1
    for m,e in zip(POS,x): c[up(m,e)-1]+=1
    s=linprog(c,A_ub=vstack([A,csr_matrix(X)]).tocsc(),b_ub=np.zeros(len(L)+2*nr),bounds=(0,1),method='highs'); return s.fun,s.x[:nS]
def cert(x,rows):
    L=list(rows); ri=[];ci=[];da=[]
    for j,r in enumerate(L):
        for m,c in r: ri.append(m-1);ci.append(j);da.append(c)
    A=csc_matrix((da,(ri,ci)),shape=(nS,len(L)),dtype=float); Z=np.zeros((nS,2*nr)); rhs=np.zeros(nS+nr); rhs[nS:]=1
    for r,m in enumerate(NEG):
        for e in(0,1): Z[up(m,e)-1,2*r+e]=1
    for m,e in zip(POS,x): rhs[up(m,e)-1]+=1
    B=vstack([hstack([A,csc_matrix(Z)]),hstack([csc_matrix((nr,len(L))),csc_matrix(np.kron(np.eye(nr),[1,1]))])]).tocsc()
    s=linprog(np.r_[np.ones(len(L)),np.zeros(2*nr)],A_eq=B,b_eq=rhs,bounds=(0,None),method='highs')
    if s.x is None: return None
    for D in(1,2,3,4,6,12,60,840):
        y=[F(int(round(v*D)),D) for v in s.x]; d={}
        for v,r in zip(y,L):
            if v:
                for m,c in r: d[m]=d.get(m,0)+c*v
        for r,m in enumerate(NEG):
            for e in(0,1): u=up(m,e); d[u]=d.get(u,0)+y[len(L)+2*r+e]
        for m,e in zip(POS,x): u=up(m,e); d[u]=d.get(u,0)-1
        if not any(d.values()) and min(y)>=0 and all(y[len(L)+2*r]+y[len(L)+2*r+1]==1 for r in range(nr)):
            return {'x':x,'y':[[L[i],str(v)] for i,v in enumerate(y[:len(L)]) if v],'z':[[m,str(y[len(L)+2*r]),str(y[len(L)+2*r+1])] for r,m in enumerate(NEG)]}
cs=set()
for x in itertools.product((0,1),repeat=n):
    im=[]
    for r in range(n):
        y=x[r:]+x[:r]; im+= [y,tuple(reversed(y))]
    cs.add(min(im))
# reflection i -> -i maps arc(i,k+1) to arc(-i-k,k+1), so reversed necklaces are equivalent
out=[]
for x in sorted(cs):
    if time.time()-t0>TM: print('TIME LIMIT'); break
    it=0; c=cert(x,rows)
    while c is None:
        f,S=lp(x,rows); it+=1
        if f>-1e-8: c=cert(x,rows); break
        new,cnt=separate(S)
        if not cnt:
            for D in range(1,400):
                R=[int(round(v*D)) for v in S]
                if max(abs(a/D-v) for a,v in zip(R,S))<1e-6: break
            print('VIOLATION x',''.join(map(str,x)),'value %.6f'%f,'D',D,'S',R,flush=True); out.append({'x':x,'S':R,'D':D,'value':f}); break
        rows|=set(new)
        if time.time()-t0>TM: print('TIME LIMIT inside',x,'value %.6f'%f); break
    if c: out.append(c); print('ok',''.join(map(str,x)),'terms',len(c['y']),'other than SSA',sum(len(r)>4 for r,_ in c['y']),'coefs',sorted({v for _,v in c['y']}),'rounds',it,'%.1fs'%(time.time()-t0),flush=True)
json.dump(out,open('cyclic_%d.json'%n,'w')); print('RESULT cyclic n',n,'cases',len(cs),'certified',sum('y' in o for o in out),'violated',sum('S' in o for o in out),'%.1fs'%(time.time()-t0))
