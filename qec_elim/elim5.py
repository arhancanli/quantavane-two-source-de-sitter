#!/usr/bin/env python3
"""One-atom elimination test for five-party holographic entropy inequalities (conjectures 1 and 2 in sec. 5 of arXiv:2108.07280).
Atoms: 0 = free bulk region b, 1..5 = regions of parties A..E, 6 = purifier. S = pure entropy function on subsets.
T(I) = min(S(I), S(I+b)). Question for a facet Q and hypothesis cone K: does S in K imply Q(T) >= 0 ?
For each choice x of the minimiser in the positive terms we look for multipliers y >= 0 on the rows of K and a split z of the negative terms with
   sum a_l S(I_l + x_l b) - sum_r (z_r0 S(J_r) + z_r1 S(J_r+b)) = sum y_i row_i.   (exact rational certificate; infeasible = violation)
usage: elim5.py MODE CLASS TMAX   MODE = c2 (all five-party inequalities in the bulk) or c1 (SSA + instances of this class only)"""
import sys,json,time,itertools,os
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix,hstack,vstack,identity
t0=time.time(); here=os.path.dirname(os.path.abspath(__file__)); N=7
def canon(m,N):
    return ((1<<N)-1)^m if m>>(N-1)&1 else m
def norm(d): return tuple(sorted((k,v) for k,v in d.items() if v))
def push(row,f,N):
    """row on labels, f = list of masks (image of each label, disjoint, union = everything) -> row on N atoms"""
    d={}
    for m,c in row:
        u=0
        for p,q in enumerate(f):
            if m>>p&1: u|=q
        u=canon(u,N)
        if u: d[u]=d.get(u,0)+c
    return norm(d)
cls=[norm({sum(1<<'ABCDE'.index(ch) for ch in k):v for k,v in f.items()}) for f in json.load(open(here+'/facets5.json'))['facets']]
perms=list(itertools.permutations(range(6)))
def orbit(row): return {push(row,[1<<p for p in pi],6) for pi in perms}
def merges():
    for i,j in itertools.combinations(range(7),2):
        r=[a for a in range(7) if a!=j]; yield (i,j),[(1<<a)|((1<<j) if a==i else 0) for a in r]
def ssa(N):
    out=set()
    for i,j in itertools.combinations(range(N),2):
        rest=[a for a in range(N) if a not in(i,j)]
        for r in range(1<<len(rest)):
            K=sum(1<<rest[t] for t in range(len(rest)) if r>>t&1); d={}
            for m,c in((K|1<<i,1),(K|1<<j,1),(K|1<<i|1<<j,-1),(K,-1)):
                m=canon(m,N)
                if m: d[m]=d.get(m,0)+c
            if norm(d): out.add(norm(d))
    return out
def restrict(rows,m):
    """rows on m labels -> all rows on m-1 labels obtained by leaving one label empty"""
    out=set()
    for row in rows:
        for e in range(m):
            f=[0]*m; k=0
            for p in range(m):
                if p!=e: f[p]=1<<k; k+=1
            d=push(row,f,m-1)
            if d: out.add(d)
    return out
def partitions(N,m):
    for f in itertools.product(range(m),repeat=N):
        if len(set(f))==m and [f.index(k) for k in range(m)]==sorted(f.index(k) for k in range(m)):
            yield [sum(1<<a for a in range(N) if f[a]==k) for k in range(m)]
def rows_for(mode,ci):
    """near = strong subadditivity, monogamy (if implied), instances in which b is merged with one party; far = all other instances"""
    near=set();far=set()
    ids=[k for k in range(len(cls))] if mode=='c2' else [ci]
    E={6:set()}
    for k in ids: E[6]|=orbit(cls[k])
    for r in E[6]:
        for (i,j),f in merges(): (near if i==0 else far).add(push(r,f,7))
    near|=ssa(7)
    for m in (5,4,3):
        E[m]=restrict(E[m+1],m+1); target=near if m==4 else far
        if mode=='c2' and m!=4: continue      # valid inequalities for at most four parties: implied by monogamy and subadditivity
        for P in partitions(7,m):
            for r in E[m]: target.add(push(r,P,7))
    near.discard(()); far.discard(()); return list(near),list(far-near)
nS=63
def mat(rows):
    ri=[];ci=[];da=[]
    for j,row in enumerate(rows):
        for m,c in row: ri.append(m-1);ci.append(j);da.append(c)
    return csc_matrix((da,(ri,ci)),shape=(nS,len(rows)),dtype=float)
def cases(row):
    """choices x for the positive terms up to the stabiliser of the row in S_6 (x is attached to the pair term, complement flips it)"""
    L=[m for m,c in row if c>0]; st=[]
    for pi in perms:
        f=[1<<p for p in pi]
        if push(row,f,6)!=row: continue
        im=[]
        for m in L:
            u=sum(f[p] for p in range(6) if m>>p&1); c=canon(u,6); im.append((L.index(c),int(c!=u)))
        st.append(im)
    seen=set();out=[]
    for x in itertools.product((0,1),repeat=len(L)):
        if x in seen: continue
        for im in st:
            y=[0]*len(L)
            for l,(k,fl) in enumerate(im): y[k]=x[l]^fl
            seen.add(tuple(y))
        out.append(x)
    return out,len(st)
def solve(row,x,rows,A):
    L=[(m,c) for m,c in row if c>0]; R=[(m,-c) for m,c in row if c<0]; nr=len(R); up=lambda m,e:canon((m<<1)|e,7)
    E=np.zeros((nS,2*nr)); rhs=np.zeros(nS+nr)
    for r,(m,c) in enumerate(R):
        rhs[nS+r]=c
        for e in(0,1): E[up(m,e)-1,2*r+e]=1
    for (m,a),e in zip(L,x): rhs[up(m,e)-1]+=a
    B=vstack([hstack([A,csc_matrix(E)]),hstack([csc_matrix((nr,A.shape[1])),csc_matrix(np.kron(np.eye(nr),[1,1]))])]).tocsc()
    s=linprog(np.r_[np.ones(A.shape[1]),np.zeros(2*nr)],A_eq=B,b_eq=rhs,bounds=(0,None),method='highs')
    if s.status==2: return 'infeasible',None
    if s.x is None: return 'status%d'%s.status,None
    for D in (1,2,3,4,6,12,60,840,27720):
        y=[F(int(round(v*D)),D) for v in s.x]
        if max(abs(float(a)-v) for a,v in zip(y,s.x))>1e-6: continue
        tot={}
        for j,v in enumerate(y[:len(rows)]):
            if v:
                for m,c in rows[j]: tot[m]=tot.get(m,0)+c*v
        for r,(m,c) in enumerate(R):
            if y[len(rows)+2*r]+y[len(rows)+2*r+1]!=c: break
            for e in(0,1): k=up(m,e); tot[k]=tot.get(k,0)+y[len(rows)+2*r+e]
        else:
            for (m,a),e in zip(L,x): k=up(m,e); tot[k]=tot.get(k,0)-a
            if not any(tot.values()) and min(y)>=0:
                return 'ok',{'x':x,'y':[[rows[j],str(v)] for j,v in enumerate(y[:len(rows)]) if v],'z':[[m,str(y[len(rows)+2*r]),str(y[len(rows)+2*r+1])] for r,(m,c) in enumerate(R)]}
    return 'unrounded',None
def primal(row,x,rows,A):
    """explicit violating S in the box 0<=S<=1"""
    L=[(m,c) for m,c in row if c>0]; R=[(m,-c) for m,c in row if c<0]; nr=len(R); up=lambda m,e:canon((m<<1)|e,7)
    c=np.zeros(nS+nr)
    for (m,a),e in zip(L,x): c[up(m,e)-1]+=a
    X=np.zeros((2*nr,nS+nr))
    for r,(m,a) in enumerate(R):
        c[nS+r]=-a
        for e in(0,1): X[2*r+e,nS+r]=1; X[2*r+e,up(m,e)-1]-=1
    G=vstack([hstack([-A.T,csc_matrix((A.shape[1],nr))]),csc_matrix(X)]).tocsc()
    s=linprog(c,A_ub=G,b_ub=np.zeros(G.shape[0]),bounds=[(0,1)]*(nS+nr),method='highs'); return s.fun,s.x[:nS]
def exact_violation(row,x,rows,A):
    f,sv=primal(row,x,rows,A); L=[(m,c) for m,c in row if c>0]; R=[(m,-c) for m,c in row if c<0]; up=lambda m,e:canon((m<<1)|e,7)
    for D in list(range(1,200))+[840,2520,27720]:
        S=[0]+[int(round(v*D)) for v in sv]
        if max(abs(a/D-v) for a,v in zip(S[1:],sv))>1e-6: continue
        if any(sum(c*S[m] for m,c in r)<0 for r in rows): continue
        val=sum(a*S[up(m,e)] for (m,a),e in zip(L,x))-sum(a*min(S[up(m,0)],S[up(m,1)]) for m,a in R)
        if val<0: return {'float':f,'S':S,'scale':D,'value':val}
    return {'float':f,'S':None}
if __name__=='__main__':
    mode,ci,TM=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); row=cls[ci]
    near,far=rows_for(mode,ci); allr=near+far; A1=mat(near); A2=mat(allr); cs,st=cases(row)
    print('START',mode,'class',ci,'rows near',len(near),'all',len(allr),'cases',len(cs),'stabiliser',st,'%.2fs'%(time.time()-t0),flush=True)
    cnt={}; out=[]; bad=[]
    for x in cs:
        if time.time()-t0>TM: print('TIME LIMIT after',sum(cnt.values()),'cases'); break
        r,c=solve(row,x,near,A1)
        if r!='ok': r,c=solve(row,x,allr,A2)
        r=r; cnt[r]=cnt.get(r,0)+1
        if r=='ok': out.append(c)
        else:
            v=exact_violation(row,x,allr,A2); bad.append({'x':x,'status':r,**v})
            print('VIOLATION' if v['S'] else 'UNDECIDED',''.join(map(str,x)),r,'float %.6f'%v['float'],'exact',v.get('value'),'S[1..63]=',v['S'][1:] if v['S'] else None,flush=True)
    json.dump({'mode':mode,'class':ci,'row':row,'cases':len(cs),'certs':out,'bad':bad},open('out_%s_%d.json'%(mode,ci),'w'))
    print('RESULT',mode,'class',ci,cnt,'of',len(cs),'%.1fs'%(time.time()-t0))
