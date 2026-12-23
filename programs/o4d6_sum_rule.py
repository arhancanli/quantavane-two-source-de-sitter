"""Theorem 31 and Proposition 32: the identities behind the sum rule, as polynomial identities over Q in all structure constants and fluxes that the O4 projection allows, with two sets of D6-branes."""
from itertools import combinations
from flint import fmpq,fmpq_mpoly_ctx,Ordering
import o4d6_lib as L
from o4d6_lib import *
L.HALF=fmpq(1,2); TR=(1,2,3,5,6); P2=list(combinations(TR,2)); P3=list(combinations(TR,3)); s=lambda t:''.join(map(str,t))
names=['N%d%d'%(i,k) for i in TR for k in TR]+['A'+s(p) for p in P2]+['H'+s(p) for p in P3]+['F'+s(p) for p in P2]+['G'+s(p) for p in P3]+['t4','T1','T2']
g=dict(zip(names,fmpq_mpoly_ctx.get(tuple(names),Ordering.degrevlex).gens()))
c={}
for i in TR:
    for k in TR: c['%d4%d'%(i,k)]=g['N%d%d'%(i,k)]                       # [e4,e_k] = N_ik e_i
for p in P2: c['4'+s(p)]=g['A'+s(p)]                                     # [e_i,e_k] = A_ik e4
f=alg(c); H=form({s(p):g['H'+s(p)] for p in P3}); F2=form({s(p):g['F'+s(p)] for p in P2}); F4=form({'4'+s(p):g['G'+s(p)] for p in P3}); j1,j2=form({'456':1}),form({'425':1}); T1,T2=g['T1'],g['T2']
S2=sum((g['N%d%d'%(i,k)]+g['N%d%d'%(k,i)])**2 for i in TR for k in TR)*fmpq(1,4); AN=sum(g['A%d%d'%(i,k)]*(g['N%d%d'%(i,k)]-g['N%d%d'%(k,i)]) for i,k in P2); T=T1+T2
star=lambda w: {tuple(x for x in TR if x not in k):v*wedge({k:1},{tuple(x for x in TR if x not in k):1})[TR] for k,v in w.items()}          # Hodge star on the five transverse directions
F4p={k:v for k,v in form({s(p):g['G'+s(p)] for p in P3}).items()}; bi=lin((1,d(F4,f)),(-1,wedge(H,F2)))[TR]; ok=[]; ctl=[]
for e in (1,-1):                                                         # t4 from the Bianchi identity of F4, either sign of the volume form
    V,V1,V2=potential((f,H,F2,F4,e*bi,[(T1,j1),(T2,j2)]),U3)
    a=lin((1,form({s(p):g['A'+s(p)] for p in P2})),(e,star(F4p))); b=lin((1,H),(e,star(F2)))
    rule=lambda x: 4*V-(dot(a,a)+dot(b,b)+2*S2+2*(x+T))
    ok+=[rule(AN)==0,12*V-V1==4*S2+2*(AN+T)]; ctl.append(rule(-AN)==0)
V,V1,V2=potential((f,H,F2,F4,g['t4'],[(T1,j1),(T2,j2)]),U3); X4=(dot(form({s(p):g['A'+s(p)] for p in P2}),form({s(p):g['A'+s(p)] for p in P2}))+dot(H,H)+dot(F2,F2)+dot(F4,F4)-2*g['t4'])*fmpq(1,4)
ok.append(V==X4+S2*fmpq(1,2)+(AN+T)*fmpq(1,2) and V1==12*X4+2*S2+4*(AN+T) and V2==144*X4+8*S2+32*(AN+T))
# one set of D6-branes with the normals e5, e6: V'' - 6 V' + 8 V in the direction d=1, y5=y6=-1
V,V1,V2=potential((f,H,F2,F4,g['t4'],[(T1,j1)]),(1,sym({'55':-1,'66':-1}),{},{})); nr=sum(g['N%d%d'%(i,k)]**2 for i in (5,6) for k in (1,2,3)); w6=sum(v*v for D in (f,H,F2,F4) for t,v in D.items() if 5 in t and 6 in t and (D is not f or (t[0]==4 and t[1]<t[2])))
ok.append(V2-6*V1+8*V==2*nr+2*w6); ctl.append(V2-6*V1+8*V==2*nr+w6)
print('letters',len(names),'| identities',ok,'| controls (must be False)',ctl)
print('RESULT sum rule, weights and one D6 set, exact over Q: %s | controls fail: %s'%(all(ok),not any(ctl)))
