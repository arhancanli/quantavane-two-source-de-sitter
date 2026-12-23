# all solutions of the quadratic constraint in U = (351)^s with s-covector in a given normal form.  usage: uorb.py CLASS  ; arithmetic mod p = 2^31-1, small rationals reconstructed; pub/exactrun.py repeats it over Q.
import sys, time, collections; t0=time.time()
from uexact import *
p=2147483647
def rat(x):
    x=int(x)%p
    for q in range(1,200):
        y=x*q%p; y=y-p if y>p//2 else y
        if abs(y)<2000: return Fr(y,q)
    return Fr(x)
def rrefp(M):
    M=np.array(M,dtype=np.int64)%p; r=0
    for c in range(M.shape[1]):
        q=np.nonzero(M[r:,c])[0]
        if len(q)==0: continue
        q=q[0]+r
        if q!=r: M[[r,q]]=M[[q,r]]
        M[r]=M[r]*pow(int(M[r,c]),p-2,p)%p; o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-M[o,c][:,None]*M[r]%p)%p; r+=1
        if r==M.shape[0]: break
    return M[:r]
def nullp(M,n):
    R=rrefp(M) if len(M) else np.zeros((0,n),np.int64); piv=[int(np.nonzero(r)[0][0]) for r in R]; out=[]
    for f in [i for i in range(n) if i not in piv]:
        v=[Fr(0)]*n; v[f]=Fr(1)
        for r,q in zip(R,piv): v[q]=-rat(r[f])
        l=int(np.lcm.reduce([x.denominator for x in v])); out.append([int(x*l) for x in v])
    return out
def setupp(name):
    idx=classes[name]; c=np.rint(np.linalg.solve(Cm[np.ix_(idx,idx)].astype(float),2*np.ones(len(idx)))).astype(int); E=sum(E0[i] for i in idx); F=sum(int(x)*E0[i].T for x,i in zip(c,idx)); H=E@F-F@E; h=np.diag(H)
    tor=torus(idx); tw=[sum(int(q)*hw[i] for i,q in enumerate(t)) for t in tor]; bl=collections.defaultdict(list)
    for a in range(27):
        for b in range(a):
            if h[a]+h[b]==0: bl[tuple(int(t[a]+t[b]) for t in tw)].append((a,b))
    U=[];W=[]
    for wt,prs in sorted(bl.items()):
        cols=[]
        for a,b in prs:
            Z=np.zeros((27,27),np.int64); Z[a,b]=1; Z[b,a]=-1; cols.append(np.concatenate([(E@Z+Z@E.T).ravel(),(F@Z+Z@F.T).ravel()]))
        M=np.array(cols).T; M=np.unique(M[M.any(1)],axis=0)
        for v in nullp(M,len(prs)):
            Z=np.zeros((27,27),np.int64)
            for x,(a,b) in zip(v,prs): Z[a,b]=x; Z[b,a]=-x
            assert not (E@Z+Z@E.T).any() and not (F@Z+Z@F.T).any(); U.append(Z); W.append(wt)
    X=np.array([Xi(Z) for Z in U]); n=len(U); cov=np.stack([(X*s[None,None]).sum((2,3)) for s in (E,F,H)],1).reshape(n,-1)
    hv=np.array(nullp(E,27)) if False else None
    # highest weight covectors m (m.E^T... ): it is enough to contract the free index M with all 27; X reduced to 78 independent entries
    rng=np.random.default_rng(0); pr=rng.integers(-3,4,size=(729,90)); Xr=(X.reshape(n,27,729)@pr)           # generic integer functionals of the e6 element, injective on e6
    Us=np.array(U); wk=collections.defaultdict(list)
    for i in range(n):
        for j in range(i,n): wk[tuple(np.array(W[i])+np.array(W[j]))].append((i,j))
    eqs=[]; mr=rng.integers(-3,4,size=(27*90,260))
    hM=[a for a in range(27)]
    for wt,ks in wk.items():
        rows=[]
        for i,j in ks:
            c_=Us[i]@Xr[j]; c_=c_+Us[j]@Xr[i] if i!=j else c_; rows.append(c_.ravel())
        M=np.array(rows)@mr[:,:len(ks)+12]
        if M.any():
            R=[[rat(x) for x in r] for r in rrefp(M.T)]; den=int(np.lcm.reduce([x.denominator for r in R for x in r])); RI=np.array([[int(x*den) for x in r] for r in R]); pv=[next(i for i,x in enumerate(r) if x) for r in R]
            assert not (M.T*den-M.T[:,pv]@RI).any(),'span'          # every constraint row is an exact rational combination of the reduced equations; ranks agree, so the spans are equal over Q
            for r in R: eqs.append({k:x for k,x in zip(ks,r) if x})
    return U,W,X,cov,eqs,tor,(E,F,H)
# polynomials: dict monomial(tuple sorted) -> Fraction
def psub(e,v,l):   # substitute x_v = l (dict of monomials of degree <=1)
    o=collections.defaultdict(Fr)
    for m,c in e.items():
        k=m.count(v); rest=tuple(x for x in m if x!=v)
        if k==0: o[m]+=c
        elif k==1:
            for a,b in l.items(): o[tuple(sorted(rest+a))]+=c*b
        else:
            for a,b in l.items():
                for a2,b2 in l.items(): o[tuple(sorted(a+a2))]+=c*b*b2
    return {m:c for m,c in o.items() if c}
import os
EXACT=bool(os.environ.get('EXACT'))
def red(eqs):
    ms=sorted({m for e in eqs for m in e},key=lambda m:(-len(m),m)); ix={m:i for i,m in enumerate(ms)}
    if not eqs: return []
    if EXACT:
        rows=[[e.get(m,Fr(0)) for m in ms] for e in eqs]; return [{m:x for m,x in zip(ms,r) if x} for r in rref(rows)]
    M=np.zeros((len(eqs),len(ms)),np.int64)
    for i,e in enumerate(eqs):
        for m,c in e.items(): M[i,ix[m]]=c.numerator*pow(c.denominator,p-2,p)%p
    return [{ms[i]:rat(r[i]) for i in np.nonzero(r)[0]} for r in rrefp(M)]
def solve(eqs,sol,out,depth=0):
    eqs=[e for e in eqs if e]
    while True:
        eqs=red(eqs)
        if any(set(e)=={()} for e in eqs): return
        lin=[e for e in eqs if max(len(m) for m in e)==1]
        if not lin: break
        e=lin[0]; v=[m for m in e if m][0][0]; l={m:-c/e[(v,)] for m,c in e.items() if m!=(v,)}; sol=dict((a,psub(b,v,l)) for a,b in sol.items()); sol[v]=l; eqs=[psub(f,v,l) for f in eqs]; eqs=[f for f in eqs if f]
    mono=[next(iter(e)) for e in eqs if len(e)==1]
    if mono:
        m=min(mono,key=lambda m:len(set(m))); 
        for v in sorted(set(m)): solve([psub(e,v,{}) for e in eqs],{**{a:psub(b,v,{}) for a,b in sol.items()},v:{}},out,depth+1)
        return
    # factor binomials x_i*(a x_j + b x_k + c): common variable
    for e in eqs:
        com=set.intersection(*[set(m) for m in e]) if all(e) else set()
        if com:
            v=min(com); solve([psub(f,v,{}) for f in eqs],{**{a:psub(b,v,{}) for a,b in sol.items()},v:{}},out,depth+1)
            q={tuple(list(m)[:list(m).index(v)]+list(m)[list(m).index(v)+1:]):c for m,c in e.items()}; solve(eqs+[q],sol,out,depth+1); return
    out.append((sol,eqs))
fm=lambda e:' '.join('%s%s'%(('%+g'%float(c)) if m==() or abs(c)!=1 else '+' if c>0 else '-',''.join('x%d'%i for i in m)) for m,c in e.items()) or '0'
def torus_test(ws):    # is there h with w.h = 1 for all weights w in the list ?
    if not ws: return True
    M=[[Fr(x) for x in w]+[Fr(1)] for w in ws]; R=rref(M); return not any(all(x==0 for x in r[:-1]) and r[-1]!=0 for r in R)
def spinA(U,H): return ['A' if any(H[a,a] for a in np.nonzero(Z)[0]) else 'B' for Z in U]
if __name__=='__main__':
    name=sys.argv[1]; U,W,X,cov,eqs,tor,s=setupp(name); n=len(U); lc=[{(int(i),):rat(r[i]) for i in np.nonzero(r)[0]} for r in rrefp(cov.T)]; ty=spinA(U,s[2]); print('%s dim U %d, %d constraints, setup %.2f s'%(name,n,len(eqs),time.time()-t0)); cw=[W[next(iter(l))[0]] for l in lc]; print('covector coordinates and weights:',[(fm(l),w) for l,w in zip(lc,cw)])
    args=[(a+';').split(';')[:2] for a in sys.argv[2:]]; forms=[tuple(int(x) for x in f.split(',')) for f,_ in args] or [(k,) for k in range(len(lc))]
    fixes=[[q.split('=') for q in b.split(',') if q] for _,b in args] if sys.argv[2:] else [[]]*len(forms)
    for f,fx in zip(forms,fixes):
        E=list(eqs)+[{**{(int(q),):Fr(1-2*k) for k,q in enumerate(a.split('-'))},**({():-Fr(b)} if b!='0' else {})} for a,b in fx]
        for k,l in enumerate(lc): E.append({**l,**({():Fr(-1)} if k in f else {})})
        out=[]; solve(E,{},out); good=0; bad=[]; seen=set()
        for sol,res in out:
            free=[i for i in range(n) if i not in sol]; key=(tuple(free),str(sorted((a,fm(b)) for a,b in sol.items() if b)),str([fm(r) for r in res]))
            if key in seen: continue
            seen.add(key); nz=[a for a,b in sol.items() if b]+free
            if torus_test([W[a] for a in nz]): good+=1
            else: bad.append((sol,res,free))
        print('normal form',f,[cw[k] for k in f],','.join('x%s=%s'%tuple(q) for q in fx),': families %d, scaled by the torus %d, left %d (%.2f s)'%(len(seen),good,len(bad),time.time()-t0),flush=True)
        for sol,res,free in bad[:int(sys.argv[0]=='x') or 6]: NS=time.time()-t0; print('   nonzero:',', '.join('x%d%s=%s %s'%(a,ty[a],fm(b),W[a]) for a,b in sorted(sol.items()) if b),'| free:',', '.join('x%d%s %s'%(i,ty[i],W[i]) for i in free),'| residual:',[fm(r) for r in res][:70],flush=True)
