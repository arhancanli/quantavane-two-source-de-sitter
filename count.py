# Second count of the real zeros of Q in the physical range: Descartes rule with bisection, exact integers only.
import sys
from flint import fmpz,fmpz_poly
def var(c):
    s=[1 if z>0 else -1 for z in c if z!=0]; return sum(1 for a,b in zip(s,s[1:]) if a!=b)
def v01(q):  # sign variations for zeros in (0,1): (x+1)^n q(1/(x+1))
    return var(fmpz_poly(q.coeffs()[::-1])(fmpz_poly([1,1])).coeffs())
def iso(q):  # number of zeros of squarefree q in (0,1) and isolating dyadic intervals
    st=[(q,0,0)];out=[]
    while st:
        q,a,k=st.pop()
        if q(fmpz(0))==0: out.append((a,k,'exact')); q=q//fmpz_poly([0,1])
        v=v01(q)
        if v==0: continue
        if v==1: out.append((a,k,'open')); continue
        n=q.degree(); h=fmpz_poly([c*fmpz(2)**(n-i) for i,c in enumerate(q.coeffs())])     # 2^n q(x/2)
        st.append((h(fmpz_poly([1,1])),2*a+1,k+1)); st.append((h,2*a,k+1))
    return out
for name,lo in (('inf',0),('fin',3)):
    try: Q=fmpz_poly([fmpz(z) for z in open('Q_%s.txt'%name).read().split()])
    except FileNotFoundError: continue
    assert Q.gcd(Q.derivative()).degree()==0
    n=Q.degree(); q=Q(fmpz_poly([lo,1])); B=0
    while max(int(abs(c)).bit_length()-int(abs(q.leading_coefficient())).bit_length()+1-(n-i)*B for i,c in enumerate(q.coeffs()[:-1]))>-10: B+=1   # all zeros below 2^B up to the usual Cauchy bound
    B+=2; r=iso(fmpz_poly([c*fmpz(2)**(B*i) for i,c in enumerate(q.coeffs())]))
    I=sorted((lo+a*2.0**(B-k),lo+(a+1)*2.0**(B-k)) for a,k,_ in r)
    print(name,'degree',n,'zeros above',lo,':',len(I)); print('  ',[('%.8g'%a,'%.8g'%b) for a,b in I])
    v=[Q(fmpz(x)) for x in (3,4,5)]; print('   signs at 3,4,5:',[1 if z>0 else -1 for z in v])
