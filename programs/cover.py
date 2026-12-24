# cover.py WORD FILES... : reads the lines "WORD share part k a=[..] par=[..] z2=[..] z3=[..] ph=[..] om=[..] ..." (WORD = CLOSED, or BOX for a test of the grid)
# and decides with exact fractions whether all parts of all shares are there and whether the shares together contain every hole of the statement.
import sys, re
from fractions import Fraction as Fr
E={}                                               # share: PAR, REG, corner, a range, par range, om range, sg; written down independently of charged_gb6.cpp
def add(n,*r): E[n]=r
S,N='sg=(0+2 h)/20','sg=(0.5+1.5 h)/20'
for r,k in (('near1',1),('near2',2),('mid',3)):
    add('a1_'+r,0,k,0,(.05,3.02),(.02,1.),(0.,.9),S); add('a3_'+r,2,k,0,(0.,.25),(0.,1.),(.15,.9),S); add('a2_'+r,1,k,0,(0.,.05),(0.,1.),(.15,1.),S); add('c1_'+r,1,k,1,(0.,.05),(0.,1.),(0.,.15),S)
    if k>1: add('a1_'+r+'_neutral',0,k,0,(.05,3.02),(.02,1.),(.9,1.),N); add('a3_'+r+'_neutral',2,k,0,(0.,.25),(0.,1.),(.9,1.),N)
add('c1_far',1,4,1,(0.,.05),(0.,1.),(0.,.15),S)
word=sys.argv[1]; got={}; msg=[]; num=r'\[([^,\]]+),([^\]]+)\]'
for fn in sys.argv[2:]:
    for l in open(fn):
        m=re.match(word+r' (\S+) part (\d+) a='+num+' par='+num+' z2='+num+' z3='+num+' ph='+num+' om='+num+r' (sg=\(\S+ h\)/20) corner (\d)',l)
        if m: g=m.groups(); v=[Fr(float(q)) for q in g[2:14]]; got.setdefault(g[0],{})[int(g[1])]=(v,g[14],int(g[15]))
H0=Fr(.3); mid_top=None
for n,(par,reg,corn,A,P,W,sg) in E.items():
    G=got.get(n,{}); rect=set()
    if not G: msg.append(n+': no line'); continue
    for k,(v,s,c) in G.items():
        x0=Fr(.1) if corn else Fr(.3); z2=(Fr(0),Fr(1)) if reg==1 else (Fr(W[0]),Fr(W[1]))
        good=s==sg and c==corn and tuple(v[4:6])==z2 and tuple(v[8:12])==(0,1,Fr(W[0]),Fr(W[1])) and v[6]==(x0 if reg==3 else 0)
        if reg==1: good&=v[7]==H0                      # h from 0 to H0
        if reg==2: good&=v[7]==1                       # h/om from 0 to 1; h<=H0 by the filter in the program
        if reg==3: good&=v[7]>=1-H0                    # x up to 1-H0 at least: meets the near charts
        if reg==4: good&=v[7]==x0
        if not good: msg.append('%s part %d: wrong range'%(n,k))
        rect.add(tuple(v[:4]))
    xs=sorted({q for r in rect for q in r[:2]}); ys=sorted({q for r in rect for q in r[2:]}); full={(a,b,c,d) for a,b in zip(xs,xs[1:]) for c,d in zip(ys,ys[1:])}
    if rect!=full or (xs[0],xs[-1],ys[0],ys[-1])!=(Fr(A[0]),Fr(A[1]),Fr(P[0]),Fr(P[1])): msg.append('%s: parts missing (%d there, %d in the grid spanned by them)'%(n,len(rect),len(full)))
# the shares together: alpha>=1/20 (a1, with A=1-4 alpha|lambda|) ; alpha<=1/20 and |lambda|<=1 (a2, c1) ; |lambda|>=1 and om>=.15 (a3)
k6=1-2*Fr(2449489743,10**9)/5                      # < 1-2 sqrt(6)/5, since 2.449489743^2 > 6
rel=[Fr(2449489743,10**9)**2>6, (1+2*Fr(3.02))**2*k6>1, (1+2*Fr(.05))**2*k6>Fr(.02), E['a1_mid'][3][0]==E['a2_mid'][3][1]==E['c1_mid'][3][1], Fr(.05)>=Fr(1,20), E['a2_mid'][5][0]==E['c1_mid'][5][1], E['a1_mid'][5][1]==E['a1_mid_neutral'][5][0]>=Fr(9,10), E['a3_mid'][5][1]==E['a3_mid_neutral'][5][0], E['a3_mid'][5][0]==Fr(.15), Fr(.3)<=Fr(3,10), H0<Fr(9,10), Fr(.25)==Fr(1,4)]
# (holes with alpha>3.02 or A<0.02 at alpha>=.05 have T''(r_h)<0; near1 is empty for om>=.9 because om<=h<=.3 there; x<=.3 is far_bound.py, except for c1, which has its own far part)
if not all(rel): msg.append('ranges of the shares do not meet: %s'%rel)
tot=sum(len(g) for n,g in got.items() if n in E); print('cover: %d shares, %d parts with the word %s'%(len([n for n in E if n in got]),tot,word))
for q in msg[:10]: print('cover:',q)
sys.exit(1 if msg else 0)
