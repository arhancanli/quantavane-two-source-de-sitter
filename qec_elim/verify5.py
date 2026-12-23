#!/usr/bin/env python3
"""Independent check of the files out_*.json written by elim5.py. Standard library only, sets instead of bit masks, exact fractions.
For every choice x (all 2^L of them, not only representatives) some relabelling must be covered by a certificate or by an explicit violation."""
import json,sys,itertools,glob
from fractions import Fraction as F
LAB='ABCDEO'; ALL=frozenset(range(7)); facets=json.load(open('facets5.json'))['facets']
def sets(m): return frozenset(a for a in range(7) if m>>a&1)
def key(s): return s if 6 not in s else ALL-s
def pure(terms,full):
    d={}
    for s,c in terms:
        s=frozenset(s); last=max(full,key=lambda z:(isinstance(z,str) and z=='O',z)); s=full-s if last in s else s
        if s: d[s]=d.get(s,0)+c
    return {s:c for s,c in d.items() if c}
L6=frozenset(LAB); classes=[pure([(k,v) for k,v in f.items()],L6) for f in facets]
def contract(row):
    bl=[]
    for a in range(7):
        for b in bl:
            if all((a in s)==(b[0] in s) for s in row): b.append(a); break
        else: bl.append([a])
    return bl
memo={}
def member(row,allowed):
    """row: dict set -> coefficient. strong subadditivity, or an instance of an allowed class"""
    k=(frozenset(row.items()),tuple(allowed))
    if k in memo: return memo[k]
    memo[k]=_member(row,allowed); return memo[k]
def _member(row,allowed):
    bl=contract(row); m=len(bl)
    comp=lambda s:key(frozenset(s))
    if m in(3,4):                     # I(X:Y|Z) for some labelling of the blocks
        for p in itertools.permutations(range(m)):
            X,Y=frozenset(bl[p[0]]),frozenset(bl[p[1]]); Z=frozenset(bl[p[2]]) if m==4 else frozenset()
            d={}
            for s,c in((X|Z,1),(Y|Z,1),(X|Y|Z,-1),(Z,-1)):
                s=comp(s)
                if s: d[s]=d.get(s,0)+c
            if {s:c for s,c in d.items() if c}==row: return True
    if m<=6:
        for q in itertools.permutations(LAB,m):
            for c in allowed:
                d={}
                for s,v in classes[c].items():
                    u=comp(frozenset().union(*[frozenset(bl[i]) for i in range(m) if q[i] in s]) if any(z in s for z in q) else frozenset())
                    if u and u!=ALL: d[u]=d.get(u,0)+v
                if {s:v for s,v in d.items() if v}==row: return True
    return False
tot=0; bad=0
for fn in sorted(glob.glob('out_*.json')):
    o=json.load(open(fn)); ci=o['class']; allowed=list(range(8)) if o['mode']=='c2' else [ci]
    row={frozenset(LAB[a] for a in range(6) if m>>a&1):c for m,c in o['row']}; assert row==classes[ci],fn
    pos=[s for s in row if row[s]>0]; assert [sum(1<<LAB.index(z) for z in s) for s in pos]==[m for m,c in o['row'] if c>0]
    at=lambda s,e:key(frozenset(LAB.index(z)+1 for z in s)|(frozenset([0]) if e else frozenset()))
    covered=set(); viol=set()
    for c in o['certs']:
        d={}
        for r,y in c['y']:
            y=F(y); assert y>0; rr={sets(m):v for m,v in r}; assert member(rr,allowed),('row not allowed',fn,rr)
            for s,v in rr.items(): d[s]=d.get(s,0)+y*v
        neg={s:-row[s] for s in row if row[s]<0}; seen=set()
        for m,z0,z1 in c['z']:
            s=frozenset(LAB[a] for a in range(6) if m>>a&1); z0,z1=F(z0),F(z1); assert min(z0,z1)>=0 and z0+z1==neg[s]; seen.add(s)
            for e,z in((0,z0),(1,z1)): k=at(s,e); d[k]=d.get(k,0)+z
        assert seen==set(neg)
        for s,e in zip(pos,c['x']): k=at(s,e); d[k]=d.get(k,0)-row[s]
        assert not any(d.values()),('identity fails',fn,c['x']); covered.add(tuple(c['x'])); tot+=1
    for v in o['bad']:
        if not v['S']: print('undecided',fn,v['x']); continue
        S={sets(m):v['S'][m] for m in range(1,64)}; S[frozenset()]=0; f=lambda s:S[key(s)]
        T=lambda s:min(S[at(s,0)],S[at(s,1)])
        val=sum(row[s]*T(s) for s in row); assert val<=v['value']<0; viol.add(tuple(v['x'])); bad+=1
        for i,j in itertools.combinations(range(7),2):      # all merged tables obey all allowed classes; SSA
            for k in range(1<<5):
                Z=frozenset(a for t,a in enumerate([a for a in range(7) if a not in(i,j)]) if k>>t&1)
                assert f(Z|{i})+f(Z|{j})>=f(Z|{i,j})+f(Z)
        for g in itertools.product(range(6),repeat=7):
            if o['mode']=='c2' and len(set(g))<6: continue
            B=[frozenset(a for a in range(7) if g[a]==k) for k in range(6)]
            for c in allowed:
                assert sum(w*f(frozenset().union(*[B[LAB.index(z)] for z in s])) for s,w in classes[c].items())>=0,(fn,g,c)
        print(fn,'VIOLATION confirmed at x =',''.join(map(str,v['x'])),'boundary value',val,'scale',v['scale'])
    # coverage
    auto=[]
    for p in itertools.permutations(LAB):
        t=dict(zip(LAB,p)); im={}
        for s,c in row.items():
            u=frozenset(t[z] for z in s); fl='O' in u; im[L6-u if fl else u]=c
        if im==row: auto.append([(pos.index(L6-u) if 'O' in u else pos.index(u),'O' in u) for u in (frozenset(t[z] for z in s) for s in pos)])
    nb=ng=0
    for x in itertools.product((0,1),repeat=len(pos)):
        st=set()
        for im in auto:
            y=[0]*len(pos)
            for l,(k,fl) in enumerate(im): y[k]=x[l]^fl
            y=tuple(y); st|={y in covered and 'c', y in viol and 'v'}
        if 'v' in st: nb+=1
        elif 'c' in st: ng+=1
        else: print('NOT COVERED',fn,x)
    print(fn,'all 2^%d choices: certified %d, violated %d, open %d'%(len(pos),ng,nb,2**len(pos)-ng-nb),'=> class',ci,'PASSES' if ng==2**len(pos) else 'FAILS' if nb else 'OPEN',flush=True)
print('RESULT certificates',tot,'violations',bad)
