# count.py : second count of the zeros of Q in the allowed range, with Descartes' rule of signs and bisection, exact integers only.
# inf: zeros in (0,infinity). fin: zeros above 1581/500 = 3.162 < sqrt(10); so no zero above sqrt(10) can be missed, and x=5 is not a zero.
from flint import fmpz,fmpz_poly
def var(c):
    s=[1 if z>0 else -1 for z in c if z!=0]; return sum(1 for a,b in zip(s,s[1:]) if a!=b)
def v01(q): return var(fmpz_poly(q.coeffs()[::-1])(fmpz_poly([1,1])).coeffs())   # sign changes of (x+1)^n q(1/(x+1)): zeros in (0,1)
def iso(q):                                                                      # isolating dyadic intervals in [0,1) of a squarefree q
    st=[(q,0,0)];out=[]
    while st:
        q,a,k=st.pop()
        if q(fmpz(0))==0: out.append((a,k)); q=q//fmpz_poly([0,1])
        v=v01(q)
        if v==0: continue
        if v==1: out.append((a,k)); continue
        n=q.degree(); h=fmpz_poly([c*fmpz(2)**(n-i) for i,c in enumerate(q.coeffs())])
        st.append((h(fmpz_poly([1,1])),2*a+1,k+1)); st.append((h,2*a,k+1))
    return out
def count(Q,a,b):                                                                # number and rough places of the zeros above a/b
    assert Q.gcd(Q.derivative()).degree()==0
    n=Q.degree(); y=fmpz_poly([a,1]); q=fmpz_poly([0]); pw=fmpz_poly([1])
    for i,c in enumerate(Q.coeffs()): q+=pw*c*fmpz(b)**(n-i); pw*=y               # b^n Q((y+a)/b)
    lead=abs(q.leading_coefficient()); B=0
    while not all(abs(c)*fmpz(2)**(i+2)<=lead*fmpz(2)**(B*(n-i)+i) for i,c in enumerate(q.coeffs()[:-1])) or 4*n>2**B: B+=1
    # then |c_i| 2^(B i) <= lead 2^(B n)/4 for i<n ; one more doubling step makes the sum of the lower terms smaller than the leading term
    B+=1; assert sum((abs(c)*fmpz(2)**(B*i) for i,c in enumerate(q.coeffs()[:-1])),fmpz(0))<lead*fmpz(2)**(B*n)   # no zero with |y|>=2^B
    r=iso(fmpz_poly([c*fmpz(2)**(B*i) for i,c in enumerate(q.coeffs())])); return sorted((a+p*2.0**(B-k))/b for p,k in r),sorted((a+(p+1)*2.0**(B-k))/b for p,k in r)
x=fmpz_poly([0,1]); assert len(count((x-1)*(x-2)*(x*x+1)*(2*x-5)*(x+7),0,1)[0])==3 and len(count((x-1)*(1000*x-1001)*(x*x-x+1),0,1)[0])==2 and len(count((x-1)*(x-2)*(2*x-5),3,2)[0])==2
print('control: known polynomials counted correctly')
for name,a,b,want in (('inf',0,1,8),('fin',1581,500,5)):
    Q=fmpz_poly([fmpz(z) for z in open('Q_%s.txt'%name).read().split()]); lo,hi=count(Q,a,b)
    print(name,'degree',Q.degree(),'zeros above',a/b,':',len(lo),['(%.6g,%.6g)'%z for z in zip(lo,hi)]); assert len(lo)==want
    if name=='fin': assert Q(fmpz(5))!=0
print('RESULT ALL CHECKS PASSED')
