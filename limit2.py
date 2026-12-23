# Scaling chart at lambda -> 1+: s=lambda-1=sigma^2, v3=z/s, v2=Y/s^(3/2), v1=X/s^(5/2), u=u_s.
# d ln s = ell.  Prints the exact limiting field (sigma=0) and all lower orders (must be empty).
from fractions import Fraction as F
from math import comb
P={}
for ln in open('betas.txt'):
    if ln[0]=='#': continue
    n,k,a,b,c,d,co=ln.split(); P.setdefault(n,[]).append((int(k),int(a),(int(b),int(c),int(d)),int(co)))
OFF={'us':0,'v3':0,'v2':-1,'v1':-3,'G':0}      # allowed lowest power of sigma in sum u^n P_n
T={}                                            # n -> {(power of sigma beyond OFF, k, e): coef}
for n in P:
    acc={}
    for k,a,e,co in P[n]:
        for j in range(a+1):
            o=2*j-5*e[0]-3*e[1]-2*e[2]-OFF[n]; acc[o,k,e]=acc.get((o,k,e),0)+co*comb(a,j)
    T[n]={x:c for x,c in acc.items() if c}
def N(n,sg,u,x,lim=False):   # x=(X,Y,z)
    r=0
    for (o,k,e),c in T[n].items():
        if lim and o: continue
        r+=c*(1 if lim else sg**o)*u**k*x[0]**e[0]*x[1]**e[1]*x[2]**e[2]
    return r
def field(sg,x,lim=False):   # x=(u,X,Y,z) -> derivatives with respect to ell=ln s, and d ln G/d ell
    u=x[0];s=sg*sg; D=-8*u*u if lim else 27*s*s-3*u*s*(8-3*s)-2*u*u*(2+3*s)**2; t=2 if lim else 2+3*s
    q=224*t**3*(1+u)**2*u**4*D; v=x[1:]
    return [u*N('us',sg,u,v,lim)/q, 5*x[1]/2-N('v1',sg,u,v,lim)/q, 3*x[2]/2-2*N('v2',sg,u,v,lim)/q, x[3]-2*N('v3',sg,u,v,lim)/q], -N('G',sg,u,v,lim)*t*u*u/q
if __name__=='__main__':
    for n in T:
        print(n,'negative orders:',{x:c for x,c in T[n].items() if x[0]<0},'odd orders:',len([1 for x in T[n] if x[0]%2]))
        L={}
        for (o,k,e),c in T[n].items():
            if o==0: L.setdefault(e,{})[k]=c
        print('   sigma^0:',L)
