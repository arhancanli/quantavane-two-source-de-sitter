# Writes sys_inf.txt and sys_fin.txt: the four fixed point equations as polynomials in v1,v2,v3 whose
# coefficients are integer polynomials in one parameter x.
#  inf: rho=1 (lambda=infinity), x=u_s ; S_chi = coefficient of the highest power of lambda in P_chi.
#  fin: beta_lambda=0 solved by u_s=x^2/10-1, lambda=(x^2-15x+20)/(3x(x-5)), x>sqrt(10), x!=5.
import sys
from flint import fmpz_poly, fmpq
P={}; count=0
for ln in open('betas.txt'):
    if ln[0]=='#': continue
    n,k,a,b,c,d,co=ln.split(); P.setdefault(n,[]).append((int(k),int(a),(int(b),int(c),int(d)),int(co))); count+=1
assert count==3143
E=['us','v2','v3','v1']           # order: quadratic, linear in v1, no v1, cubic in v1
def out(fn,S):
    with open(fn,'w') as f:
        for i,s in enumerate(S):
            g=fmpz_poly([])
            for q in s.values(): g=g.gcd(q)
            if g.leading_coefficient()<0: g=-g
            print(fn,E[i],'common factor removed:',g.factor(),'monomials',len(s),'max degree in x',max((q//g).degree() for q in s.values()))
            for e,q in sorted(s.items()):
                q=q//g
                f.write('%d %d %d %d %d '%(i,*e,q.degree())+' '.join(str(c) for c in q.coeffs())+'\n')
x=fmpz_poly([0,1])
S=[]
for n in E:
    top=5 if n=='us' else 6; s={}
    for k,a,e,co in P[n]:
        if a==top: s[e]=s.get(e,fmpz_poly([]))+co*x**k
    S.append({e:q for e,q in s.items() if q!=0})
out('sys_inf.txt',S)
num=fmpz_poly([20,-15,1]); den=3*fmpz_poly([0,-5,1]); u=fmpz_poly([-10,0,1])
S=[]
# check of the parametrisation: 27(1-l)^2+3u(11-3l)(1-l)-2u^2(1-3l)^2=0 with l=num/den, u=u/10
l,d=num,den
chk=2700*(d-l)**2+30*u*(11*d-3*l)*(d-l)-2*u*u*(d-3*l)**2
print('beta_lambda vanishes identically on the curve:',chk==0)
assert chk==0
for n in E:
    top=5 if n=='us' else 6; s={}
    for k,a,e,co in P[n]:
        s[e]=s.get(e,fmpz_poly([]))+co*u**k*10**(9-k)*num**a*den**(top-a)
    S.append({e:q for e,q in s.items() if q!=0})
out('sys_fin.txt',S)

print('RESULT ALL CHECKS PASSED')
