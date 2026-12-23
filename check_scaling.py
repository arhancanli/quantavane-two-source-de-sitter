# (1) the published leading law u=C s^(241/448), v=alpha/s does not solve the flow equation: exact exponents of the terms of N_us
# (2) derivation of the published numbers 241/448, 17/448 and alpha from the same polynomials (w^2 terms dropped)
from fractions import Fraction as F
from limit import LIM,P
from math import comb
a=F(241,448)
print('published numbers: ',F(7712,14336),F(544,14336),F(272,7168),' = 241/448, 17/448, 17/448')
best={}
for k,l,e,co in P['us']:
    for j in range(l+1):
        o=j-sum(e)+a*(k-6); best.setdefault(o,{}); best[o][(k,e)]=best[o].get((k,e),0)+co*comb(l,j)
al=(F(1,224),F(3,112),F(1,28))
rows=[]
for o in sorted(best):
    m={x:c for x,c in best[o].items() if c}
    if m: rows.append((o,sum(c*al[0]**e[0]*al[1]**e[1]*al[2]**e[2] for (k,e),c in m.items()),m))
for o,v,m in rows[:5]: print('power of s in N_us/u^6:',o,'=%.4f'%float(o),'coefficient at alpha, C=1: %.6g'%float(v),m if len(m)<8 else '')
assert rows[0][0]<0 and rows[0][1]!=0
print('the most singular term does not vanish: d ln u/d ln s diverges like s^(%s) instead of tending to 241/448'%rows[0][0])
