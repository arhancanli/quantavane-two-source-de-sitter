"""Field content (O-plane parities) and polynomial system for d=4 with given O-planes and source sets.
system(ops, srcs, prog): ops = list of (p, dirs) that project; srcs = list of (p, dirs) that may contribute (t_I free).
Returns ctx, names, gens, polys (dict key->polynomial that must vanish).  Lam and t_k are variables."""
from itertools import combinations
import flint
from flint import fmpq_mpoly_ctx, Ordering, fmpq
import equations_a as EA, equations_b as EB
def par(k,dirs): return (-1)**sum(1 for i in k if i not in dirs)
def ok(kind,k,q,ops):
    for p,D in ops:
        if kind=='f': want=1
        elif kind=='H': want=-1
        else: want=(-1)**((9-p+(8-p-q)//2)%2)
        if par(k,D)!=want: return False
    return True
def content(ops,n=6):
    IIA=ops[0][0]%2==0; r=range(1,n+1); V=[]
    for a in r:
        for b,c in combinations(r,2):
            if ok('f',(a,b,c),0,ops): V.append(('f',(a,b,c)))
    for k in combinations(r,3):
        if ok('H',k,3,ops): V.append(('H',k))
    for q in ((0,2,4,6) if IIA else (1,3,5)):
        for k in combinations(r,q):
            if ok('F',k,q,ops): V.append(('F%d'%q,k))
    return V
def system(ops,srcs,prog='A',n=6,d=4,sub=None,extra=()):
    V=content(ops,n); IIA=ops[0][0]%2==0
    names=[v[0]+'_'+''.join(map(str,v[1])) for v in V]+['t%d'%i for i in range(len(srcs))]+['Lam']+list(extra)
    ctx=fmpq_mpoly_ctx.get(names,Ordering.degrevlex); g=dict(zip(names,ctx.gens())); one=ctx.constant(1)
    val=(lambda nm: g[nm]) if sub is None else (lambda nm: sub(g).get(nm,g[nm]))
    if sub is not None:
        S=sub(g); val=lambda nm: S.get(nm,g[nm])
    f={};H={};Fs={q:{} for q in ((0,2,4,6) if IIA else (1,3,5))}
    for v,nm in zip(V,names):
        x=val(nm)
        if type(x) is not int and x==0: continue
        if type(x) is int and x==0: continue
        if v[0]=='f': f[v[1]]=x
        elif v[0]=='H': H[v[1]]=x
        else: Fs[int(v[0][1])][v[1]]=x
    src=[(p,{(i,i):one for i in D},'s',val('t%d'%k)) for k,(p,D) in enumerate(srcs)]
    M=EA if prog=='A' else EB
    out=M.residuals(n,d,f,val('Lam'),H,Fs,src,one*fmpq(1,2))
    for k,(p,D) in enumerate(srcs):
        perp=tuple(i for i in range(1,n+1) if i not in D); key=('BI',)+perp
        out[key]=out.get(key,0)-val('t%d'%k)
    P={k:v for k,v in out.items() if not (type(v) is int and v==0) and v!=0}
    return ctx,names,g,P
CL={ # name: (O-planes, sources with free t).  C.. = classes with known solutions, used as controls
 's66':([(6,(1,2,3)),(6,(1,4,5))],[(6,(1,2,3)),(6,(1,4,5))]),
 's55':([(5,(1,2)),(5,(3,4))],[(5,(1,2)),(5,(3,4))]),
 'm46':([(4,(4,)),(6,(1,2,3))],[(4,(4,)),(6,(1,2,3))]),
 'm57':([(5,(1,2)),(7,(2,4,5,6))],[(5,(1,2)),(7,(2,4,5,6))]),
 's6':([(6,(1,2,3))],[(6,(1,2,3)),(6,(1,4,5))]),
 's5':([(5,(1,2))],[(5,(1,2)),(5,(3,4))]),
 'm4':([(4,(4,))],[(4,(4,)),(6,(1,2,3))]),
 'm6':([(6,(1,2,3))],[(6,(1,2,3)),(4,(4,))]),
 'm5':([(5,(1,2))],[(5,(1,2)),(7,(2,4,5,6))]),
 # controls: known de Sitter classes with three or four sets
 'C55':([(5,(1,2)),(5,(3,4))],[(5,(1,2)),(5,(3,4)),(5,(5,6))]),
 'C66':([(6,(1,2,3)),(6,(1,4,5))],[(6,(1,2,3)),(6,(1,4,5)),(6,(2,5,6)),(6,(3,4,6))]),
 'C46':([(4,(4,)),(6,(1,2,3))],[(4,(4,)),(6,(1,2,3)),(6,(1,5,6))]),
 'C5577':([(5,(1,2)),(5,(3,4)),(7,(2,4,5,6))],[(5,(1,2)),(5,(3,4)),(7,(2,4,5,6)),(7,(1,3,5,6))]),
}
