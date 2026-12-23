"""Rank one, exact: every solution has the fields of fields.py.
The O6-invariant fields have 30 components.  Four vanish by the argument in the paper (F_1346, F_1356, F_1256, F6).  Nine others are names of letters: F0 = F, H_456 = F h, H_236 = F k,
F_14 = F a, F_15 = F b, F_16 = F g, F_1246 = -w, F_1245 = c, F_1345 = q.  The remaining 17 and the brackets l4 = [e6,e4]_1, l5 = [e6,e5]_1 are free
unknowns here.  Each line below takes one equation of program A (two times with multiples of others added), inserts what is already known and finds (unit) x (unknown - value of fields.py);
the unit is a monomial in n, p, x, z, F, w, which are all different from 0.  So the unknown has this value.  Nothing is divided by a, b, g, y, c, q."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import fields; from fields import *
U=['l4','l5','h0','k4','k5','k6','u24','u25','u26','u34','u35','u36','f14','f15','f16','f24','f25','f26','f34','f35','f36','c2345','c2346','c2356','c1245','c1345','c1246']
c2=fmpq_mpoly_ctx.get(U+N,Ordering.degrevlex); G=dict(zip(U+N,c2.gens())); o=c2.constant(1); lift=lambda v:v.compose(*[G[i] for i in N],ctx=c2)
al={K:lift(v) for K,v in algebra().items()}; al[(1,6,4)]=G['l4']; al[(1,6,5)]=G['l5']; H,F2,F4=fluxes(); val={'l4':algebra()[(1,6,4)],'l5':algebra()[(1,6,5)],'h0':H[(4,5,6)]}
Hg={(4,5,6):G['h0']}; F2g={}; F4g={}
for j in (4,5,6):
    Hg[(2,3,j)]=G['k%d'%j]; val['k%d'%j]=H[(2,3,j)]
    for i in (2,3): Hg[(1,i,j)]=G['u%d%d'%(i,j)]; val['u%d%d'%(i,j)]=H.get((1,i,j),0*one)
    for i in (1,2,3): F2g[(i,j)]=G['f%d%d'%(i,j)]; val['f%d%d'%(i,j)]=F2.get((i,j),0*one)
for K in U[-6:]: kk=tuple(int(i) for i in K[1:]); F4g[kk]=G[K]; val[K]=F4.get(kk,0*one)
src=[(6,{(i,i):o for i in (1,2,3)},'s',G['t']),(4,{(4,4):o},'s',-G['T'])]
E=EA.residuals(6,4,al,G['L'],Hg,{0:{():G['F']},2:F2g,4:F4g,6:{}},src,o*fmpq(1,2)); E={''.join(map(str,K)):v for K,v in E.items() if type(v) is not int}
E['BI456']+=G['t']; E['BI12356']+=G['T']
known={i:lift(val[i]) for i in ('h0','k6','f14','f15','f16','c1245','c1345','c1246')}
def cur(q_): return q_.compose(*[known.get(i,G[i]) for i in U+N],ctx=c2)
A_,B_,X_,n_,w_=(G[i] for i in ('a','b','x','n','w')); h2=fmpq(1,2)
order=[('u24',[('BI124',o)]),('u25',[('BI125',o)]),('u34',[('dH1456',o)]),('u35',[('BI135',o)]),('c2345',[('eC145',o)]),('c2346',[('eC146',o)]),('c2356',[('eC156',o)]),('f36',[('eH36',o)]),('f26',[('eH26',o)]),('k5',[('BI235',o)]),
 ('u26',[('eC4',o)]),('k4',[('dH2456',o)]),('f35',[('eH35',o)]),('u36',[('BI136',o)]),('l5',[('E46',o),('eH16',A_*h2)]),('l4',[('E56',X_*n_),('eH16',X_*n_*B_*h2),('BI12346',w_*h2),('BI236',-A_*w_*h2)]),('f34',[('eH34',o)]),('f25',[('eH25',o)]),('f24',[('eH24',o)])]
bad=0; units='npxzFw'
for fld,cmb in order:
    q_=sum((cur(E[e])*mu for e,mu in cmb),0*o); unit=q_.derivative((U+N).index(fld)); ok=len(unit)==1 and q_==unit*(G[fld]-lift(val[fld]))
    if ok: ok=all(int(d)==0 or (U+N)[i] in units for i,d in enumerate(next(iter(unit.terms()))[0]))
    bad+=not ok; print('%-5s = %-22s from %-24s unit %-8s %s'%(fld,str(val[fld]),' + '.join(e for e,_ in cmb),str(unit),'ok' if ok else 'FAILED')); known[fld]=lift(val[fld])
left=[i for i in U if i not in known]; R,no=residuals(); names=sorted(''.join(map(str,K)) for K in R)
same=all(cur(E[K_])==lift(R.get(K,0*one)) for K,K_ in ((K,''.join(map(str,K))) for K in R))
print('unknowns without a value:',left,'| equations of program A',no,', not identically zero',len(names),':',' '.join(names)); print('RESULT 19 unknowns fixed by linear equations:',bad==0 and not left and len(order)==19,'| 19 residuals left:',len(names)==19 and same)
