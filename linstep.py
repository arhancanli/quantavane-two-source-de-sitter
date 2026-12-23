import sys; NAME=sys.argv[1]; sys.argv=['x',NAME]; exec(open('uorb.py').read().split("if __name__=='__main__':")[0])
U,W,X,cov,eqs,tor,s=setupp(NAME); n=len(U); ty=spinA(U,s[2]); lc=[{(int(i),):rat(r[i]) for i in np.nonzero(r)[0]} for r in rrefp(cov.T)]
E=list(eqs)
for k,l in enumerate(lc): E.append({**l,**({():Fr(-1)} if k==0 else {})})
sol={}
while True:
    E=red(E); lin=[e for e in E if e and max(len(m) for m in e)==1]
    if not lin: break
    e=lin[0]; v=[m for m in e if m][0][0]; l={m:-c/e[(v,)] for m,c in e.items() if m!=(v,)}; sol=dict((a,psub(q,v,l)) for a,q in sol.items()); sol[v]=l; E=[f for f in (psub(f,v,l) for f in E) if f]
free=[i for i in range(n) if i not in sol]
if NAME=='3A1':
    pass
print(NAME,'dim U',n,'covector',[(fm(l),W[next(iter(l))[0]]) for l in lc]); import collections as C_
print('after linear elimination: free',len(free),'by weight type',dict(C_.Counter(ty[i] for i in free)),'; forced to zero:',[(a,W[a]) for a,q in sorted(sol.items()) if not q]); print('weights of the free coordinates',sorted(C_.Counter(W[i] for i in free).items())); print(len(E),'remaining equations; %.2f s'%(time.time()-t0))
