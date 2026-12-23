# EXACT (integers): all 3^6 weighted diagrams of E6 -> candidates for sl2 subalgebras (superset), then the index rule of a gauge algebra whose Levi part contains the sl2.
# Rule: 27 = adj(s) + rad + W + trivial, W symplectic, index(W) = 2j, index(rad) = 4j - 4, where 6j = index of the 27 (index of the n-dimensional irrep = n(n^2-1)/6).
import itertools, collections
E=[(0,2),(2,3),(3,4),(4,5),(1,3)]; C=[[2 if i==j else -1 if (i,j) in E or (j,i) in E else 0 for j in range(6)] for i in range(6)]
om=[4,3,5,6,4,2]   # 3*omega_1 in simple roots
W={(1,0,0,0,0,0):(0,)*6}; todo=list(W)
while todo:
    l=todo.pop()
    for i in range(6):
        if l[i]>0:
            m=tuple(l[k]-C[i][k] for k in range(6)); 
            if m not in W: W[m]=tuple(W[l][k]+(k==i) for k in range(6)); todo.append(m)
R={tuple(int(k==i) for k in range(6)) for i in range(6)}; grow=True
ip=lambda a,i:sum(a[k]*C[k][i] for k in range(6))
while grow:
    new={tuple(a[k]+(k==i) for k in range(6)) for a in R for i in range(6) if ip(a,i)<0}-R; grow=bool(new); R|=new
assert len(W)==27 and len(R)==36
def parts(ev):
    c=collections.Counter(ev); 
    if any(c[k]!=c[-k] for k in c): return None
    p={}
    for k in range(max(c)+1):
        m=c[k]-c[k+2]
        if m<0: return None
        if m: p[k+1]=m
    return p
ind=lambda n:n*(n*n-1)//6
out=[]; ncand=0
for a in itertools.product(range(3),repeat=6):
    t=sum(x*y for x,y in zip(om,a))
    if t%3 or not any(a): continue
    p=parts([t//3-sum(x*y for x,y in zip(k,a)) for k in W.values()]); q=parts([s*sum(x*y for x,y in zip(r,a)) for r in R for s in (1,-1)]+[0]*6)
    if not p or not q: continue
    ncand+=1; tot=sum(ind(n)*m for n,m in p.items()); assert tot%6==0; j=tot//6
    if 3 not in p: continue
    r=dict(p); r[3]-=1; ns=[n for n in sorted(r) if n>1 and r[n]>0]; sol=[]
    for w in itertools.product(*[range(0,r[n]+1,1 if n%2==0 else 2) for n in ns]):
        if sum(ind(n)*m for n,m in zip(ns,w))==2*j: sol.append({n:m for n,m in zip(ns,w) if m})
    out.append((j,sorted(p.items(),reverse=True),sol,a))
print('candidate sl2 classes',ncand,'with a 3 in the 27:',len(out))
for o in sorted(out): print('j=%d 27=%s  W: %s'%(o[0],' '.join('%d^%d'%x for x in o[1]),o[2] or 'IMPOSSIBLE'),' diagram',''.join(map(str,o[3])))
