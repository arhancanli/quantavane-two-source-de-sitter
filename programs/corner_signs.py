from fractions import Fraction as F
def cor(n,a):
    lam=F((n-1)**2+(n-2)*(n-3)*a)/(n*(n+1)); T=1+2*a; T1=(n-1)+2*(n-3)*a; T2=(n-1)*(n-2)*T-8*a*(n-1)+12*a; tau=T1/T; rho=2*tau-T2/T1
    return (F(2*(n+1))*rho/tau/n-2)*(2*n+2+2*tau)-4*(n+2)*tau/n, lam, n*(n-1)*(((n-1)+(n-3)*a-(n+1)*lam)/(n-1))
for n in range(3,11):
    v=[cor(n,F(i,200))[0]>=0 for i in range(1,4000)]; ch=[]
    for i in range(1,3999):
        if v[i-1]!=v[i]:
            lo,hi=F(i,200),F(i+1,200); s=v[i-1]
            for _ in range(20):
                mid=(lo+hi)/2
                if (cor(n,mid)[0]>=0)==s: lo=mid
                else: hi=mid
            ch.append(round(float(hi),5))
    print('D=%d small a: %s; sign changes at a = %s; a=10^4: %s'%(n+2,'grows' if not v[0] else 'no',ch,'grows' if cor(n,F(10**4))[0]<0 else 'no'))
