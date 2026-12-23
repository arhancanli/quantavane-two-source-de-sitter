#!/usr/bin/env python3
"""Exact check of Theorem 2 and Corollary 3 (three parties). Fractions, standard library only.
Q_c = -I3(A:B:C) + sum c_ij I(i:j), ij the six pairs of {A,B,C,O}. Table rows are written on the regions b,A,B,C,O.
 1. The identity of the proof of 'passes'. It is affine in the six weights, so seven affinely independent weights are enough.
 2. The construction of the proof of 'fails' for 40 random weights and for a list of t: all 4^5 bulk instances and the boundary value.
 3. Corollary 3: the ratio on the boundary. Controls: wrong statements that must be rejected."""
import itertools,random,sys
from math import gcd
from fractions import Fraction as F
bad=0
def check(ok,text):
    global bad
    if not ok: bad+=1
    print(('ok      ' if ok else 'FAILED  ')+text)
PAIRS=['AB','AC','BC','AO','BO','CO']; REG=['A','B','C','AB','AC','BC','ABC']
def law(c):
    """coefficients of Q_c on the seven regions without O"""
    d={'A':F(-1),'B':F(-1),'C':F(-1),'AB':F(1),'AC':F(1),'BC':F(1),'ABC':F(-1)}; comp={'O':'ABC','AO':'BC','BO':'AC','CO':'AB'}
    for p,w in c.items():
        for s,v in ((p[0],w),(p[1],w),(p,-w)): d[comp.get(s,s)]+=v
    return d
ATOMS='bABCO'
def key(s): s=frozenset(s); return frozenset(ATOMS)-s if 'O' in s else s
def row(terms):
    d={}
    for s,v in terms:
        k=key(s)
        if k: d[k]=d.get(k,0)+v
    return {k:v for k,v in d.items() if v}
def identity(c,wrong=False):
    """p_A S(AO)+p_B S(BO)+p_C S(CO) - [(q_A-p_A) S(Ab)+p_A S(A)+q_B S(B)+q_C S(C)+q_O S(O)] = Q_c(with Ab) + p_A I(b:O|A), up to purity"""
    w=lambda s:c[s]; p={'A':1-w('BC')-w('AO'),'B':1-w('AC')-w('BO'),'C':1-w('AB')-w('CO')}
    q={r:1-sum(v for k,v in c.items() if r in k) for r in 'ABCO'}
    left=row([('AO',p['A']),('BO',p['B']),('CO',p['C']),('Ab',-(q['A']-p['A'])),('A',-p['A']),('B',-q['B']),('C',-q['C']),('O',-q['O'])])
    inst=[(''.join('Ab' if z=='A' else z for z in s),v) for s,v in law(c).items()]; a=p['A']*(2 if wrong else 1)
    return left==row(inst+[('AO',a),('Ab',a),('A',-a),('AbO',-a)]) and q['A']-p['A']==w('BC')-w('AB')-w('AC')
basis=[{k:F(0) for k in PAIRS}]+[{k:F(int(k==j)) for k in PAIRS} for j in PAIRS]
check(all(identity(c) for c in basis),'passes: the identity holds for seven affinely independent weights, hence for all')
def relabel(c,t): return {k:c[min((t[k[0]]+t[k[1]],t[k[1]]+t[k[0]]),key=lambda s:s not in PAIRS)] for k in PAIRS}
def apply(d,B):                                            # value of a law on the table F of the groups B
    return sum(v*B(s) for s,v in d.items())
rnd=random.Random(7); sym=True   # fixed seed
for _ in range(20):
    c={k:F(rnd.randint(0,9),30) for k in PAIRS}; S={}
    for r in range(3):
        for s in itertools.combinations('ABCO',r): S[frozenset(s)]=S[frozenset('ABCO')-frozenset(s)]=F(rnd.randint(0,99) if s else 0)
    for t in itertools.permutations('ABCO'):
        t=dict(zip('ABCO',t)); sym&=apply(law(c),lambda s:S[frozenset(t[z] for z in s)])==apply(law(relabel(c,{v:k for k,v in t.items()})),lambda s:S[frozenset(s)])
check(sym,'Q_c keeps its form under the 24 relabellings of A,B,C,O')
INV=list(itertools.product(range(4),repeat=5)); IDX={'A':1,'B':2,'C':4}
def tables(g,s,m):
    """S = g GHZ(A,B,C,O) + s PT(b,A,B,C) + sum m_ij Bell(i,j), index = bit mask over b,A,B,C,O"""
    S=[]
    for X in range(32):
        a=[X>>i&1 for i in range(5)]; k=sum(a[1:]); l=sum(a[:4])
        S.append(g*(0<k<4)+s*(0,1,2,1,0)[l]+sum(w for p,w in m.items() if a[ATOMS.index(p[0])]!=a[ATOMS.index(p[1])]))
    return S
def test(c,g,s,m):
    """(minimum of Q_c over all 4^5 bulk instances, boundary value of Q_c), multiplied by one positive integer"""
    S=tables(g,s,m); d=law(c); n=1
    for v in list(S)+list(d.values()): n=n*v.denominator//gcd(n,v.denominator)
    S=[int(v*n) for v in S]; d=[(sum(IDX[z] for z in r),int(v*n)) for r,v in d.items()]
    low=None
    for f in INV:
        B=[0,0,0,0]
        for a,l in enumerate(f): B[l]|=1<<a
        v=sum(w*S[(B[0] if r&1 else 0)|(B[1] if r&2 else 0)|(B[2] if r&4 else 0)] for r,w in d)
        if low is None or v<low: low=v
    T=lambda r:min(S[r<<1],S[r<<1|1])
    return low,sum(w*T(r) for r,w in d)
def construct(c):
    s=sum(c.values()); x,y,z=c['AB'],c['AC'],c['BC']; merge=min(2*(x+y),2*(x+z),2*(y+z),F(2)); t0=x+y+z
    if not(s<1 and merge>t0): return None
    sq=sum(v*v for v in c.values()); gap=[sq-sum(c[k]*r[k] for k in PAIRS) for t in itertools.permutations('ABCO') for r in [relabel(c,dict(zip('ABCO',t)))] if r!=c]
    M=max([F(1)]+[merge/(2*v) for v in gap]); m={k:M*(1-c[k]) for k in PAIRS}
    return (2*M*(s-sq)+(merge+t0)/2)/(1-s),F(1),m
def strict(c): x,y,z=c['AB'],c['AC'],c['BC']; return x<y+z and y<x+z and z<x+y and sum(c.values())<1
done=0; good=True; none=0
while done<40:
    N=rnd.randint(8,40); c={k:F(rnd.randint(0,N//3),N) for k in PAIRS}
    if sum(c.values())>=1: continue
    k=construct(c)
    if (k is not None)!=strict(c): good=False
    if k is None: none+=1; continue
    low,val=test(c,*k); good&=low>=0>val; done+=1
check(good,'fails: %d random weights with a strict triangle ABC, all 1024 bulk instances >= 0 and boundary value < 0'%done)
check(none>0,'control: no construction for %d weights without a strict triangle'%none)
good=True
for t in [F(1,1000),F(1,100),F(1,7),F(1,4),F(3,10),F(33,100)]:
    c=dict.fromkeys(PAIRS,F(0)); c.update(AB=t,AC=t,BC=t); s=(1-3*t)/(4*t); m={'AO':s,'BO':s,'CO':s}; low,val=test(c,F(1),s,m)
    S=tables(F(1),s,m); T=lambda r:min(S[r<<1],S[r<<1|1]); I3=T(1)+T(2)+T(4)-T(3)-T(5)-T(6)+T(7); tot=2*(T(1)+T(2)+T(4))-T(3)-T(5)-T(6)
    good&=low==0>val and I3/tot==4*t/(3*(1+t))>t
check(good,'Corollary 3: six values of t < 1/3, bulk minimum 0, I3 = 4t/(3(1+t)) (sum of the three I) on the boundary')
check(not all(identity(c,True) for c in basis),'control: the identity with twice the strong subadditivity term is rejected')
c=dict.fromkeys(PAIRS,F(0)); c.update(AB=F(1,8),AC=F(1,8),BC=F(1,8)); check(test(c,F(1),F(1),{'AO':F(1),'BO':F(1),'CO':F(1)})[0]<0,'control: the 14-qutrit state violates the inequality with t = 1/8 in the bulk')
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d CHECKS FAILED'%bad); sys.exit(bad>0)
