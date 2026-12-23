# U(a,b) = sum_l (2l+1) [Ahat_l(a-b) - Ahat_l(a+b)]^3, Ahat_l(q) = pi^2/(4 sinh^2(pi q/2)) [ pi q coth(pi q/2) P_l(q^2) - 2/(2l+1) ]
from fractions import Fraction as F
from flint import arb, ctx
ctx.prec=300
def legsq(L):
    P=[[F(1)],[F(0),F(1)]]
    for l in range(1,L): 
        a=[F(0)]+[F(2*l+1,l+1)*c for c in P[l]]; b=P[l-1]
        for i,c in enumerate(b): a[i]-=F(l,l+1)*c
        P.append(a)
    return P
L=40; Leg=legsq(L)
def Ptab(q):   # q rational; moments m_k with m_k = i^k n_k : (k+2)M_{k+1}=k M_{k-1}+ i q M_k
    n=[F(1)]     # M_k = i^k n_k ->  (k+2) n_{k+1} = q n_k - k n_{k-1}
    for k in range(2*L+1): n.append((q*n[k]-(k*n[k-1] if k else 0))/(k+2))
    out=[]
    for l in range(L+1):
        s=F(0); c=Leg[l]
        for i,x in enumerate(c):
            if x:
                for j,y in enumerate(c):
                    if y: s+=x*y*n[i+j]*(-1)**((i+j)//2)
        out.append(s)
    return out
def A(q):
    u=arb.pi()*arb(q.numerator)/q.denominator; T=Ptab(q); sh=(u/2).sinh(); co=(u/2).cosh()/sh
    return [arb.pi()**2/(4*sh*sh)*(u*co*arb(p.numerator)/p.denominator-arb(2)/(2*l+1)) for l,p in enumerate(T)],T
for a,b in ((F(4),F(1)),(F(3),F(1)),(F(7,2),F(1)),(F(5),F(2)),(F(5,2),F(1,2))):
    x,T=A(a-b); y,_=A(a+b)
    s=[(2*l+1)*(x[l]-y[l])**3 for l in range(L+1)]
    U=sum(s); tail=arb(1)/(2*L**4)
    print(a,b,'U=',U.str(8),'terms',[t.str(4,radius=False) for t in s[:6]],'max tail',tail.str(3,radius=False), 'negative' if (U+tail)<0 else 'undecided')
x,T=A(F(3)); print('P_l(9):',T[:5],'Ahat',[v.str(5,radius=False) for v in x[:6]])
