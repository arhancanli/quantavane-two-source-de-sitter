# Reads the output of "boxes sample": at each point the test that closed the box is checked from the definitions of README.md at 90 positions (50 digits).
import sys, random
from fractions import Fraction as Fr
from decimal import Decimal as D, getcontext
getcontext().prec=60; random.seed(3)
def d(x): return D(x.numerator)/D(x.denominator)
def test(be,ga,nu,kind,w):
    mu=be*nu;n=1/mu;N=n-1;e=1-be;B=be*n;th=2/((n+1)*be);q=be*be*(1+e*ga);dl=q-be*be;X=2*be-dl*th;la=e*e+dl*(1+th);k1=1-q-la*(n+1)/N;b=N/(n+1);y0=1-b*la;c=y0*(n*X-N*be*(1+la))/(n+1-n*la);cp=0 if kind==3 else y0-c-w*k1
    if q<=0 or la<=0 or k1<=0: return 'point not admissible'
    def LF(Y): s=(-Y).exp(); L=la*(2*Y/N).exp(); return s,L,1-L-X*s+q*s*s
    hi=(N/2)*(1/la).ln(); lo=k1*D('1e-12')
    if LF(lo)[2]<=0: return 'f not positive at the start'
    for _ in range(150):
        m=(lo+hi)/2
        if LF(m)[2]>0: lo=m
        else: hi=m
    Yc=lo; pos=[Yc*(1-D(10)**(D(-i)/3)) for i in range(24,0,-1)]+[Yc*D(i)/40 for i in range(39,0,-1)]+[Yc*D(10)**(D(-i)/3) for i in range(5,32)]; pos=sorted(set(pos),reverse=True); flag=True
    bh=1/max(D(1),(1+e*ga).sqrt())
    for Y in pos:
        s,L,f=LF(Y)
        if f<=0: continue
        z=1-b*L-c*s-cp*s*s; sg=1+B*s; g=bh/sg; rf=-2*L+N*X*s-2*N*q*s*s; rz=-2*b*L+N*c*s+2*N*cp*s*s
        T=[(n+1)*(1-(n-2)*be*s)*z*z,sg*rf*z,-sg*f*rz,-sg*N*f*z,-2*sg*f,2*N*n*be*s*f*z]; W=sum(T); M=sum(map(abs,T))
        if W>M*D('1e-45') or z<=0: flag=False
        if kind==3:
            if not flag: return 'W > 0'
            continue
        def ok(p):
            for a in (1,D('0.9'),D(random.random())):
                P=p*a; E=P*P/f; x=[g*(n+1)**2*(1-P),-g*N/sg*P*(n+1-n*P),g*2*(n+1)*E,-(n+3)*E]; u=g*g*(n+1-n*P)**2
                if sum(x)<-D('1e-40')*sum(map(abs,x)) or u-E<-D('1e-40')*u: return False
            return True
        if not ok((1+mu)/(1+nu)*(1-s)) and not (w!=0 and flag and f/z<(n+1)/n and ok(f/z)): return 'neither bound at s=%.3g'%s
    return ''
cnt={}; bad=0; nw=0; ctl=[0,0]
for line in sys.stdin:
    w=line.split()
    if not w or w[0]!='H': continue
    x,y,t,W=[Fr(float.fromhex(a)) for a in (w[2],w[3],w[4],w[6])]; be,ga=(x,y) if w[1]=='1' else (x*y,1/y); r=int(w[5]); cnt[r]=cnt.get(r,0)+1; nw+=r==2 and W!=0
    m=test(d(be),d(ga),d(t),r,d(W)) if r>1 else 'not closed or called empty'
    if m: bad+=1; print('WRONG',m,line.strip()) if bad<9 else 0
    if r==2 and ga<0 and ctl[0]<40: ctl[0]+=1; ctl[1]+=test(d(be),d(ga),d(t),3,D(0))!=''
print('points',sum(cnt.values()),'first kind',cnt.get(2,0),'(%d with z)'%nw,'second kind',cnt.get(3,0),'wrong',bad,'; control: second kind claimed where it is false',ctl[0],'refused',ctl[1])
fail=bad or not cnt or ctl[0]==0 or ctl[1]<ctl[0]; print('RESULT rules','FAILED' if fail else 'OK'); sys.exit(bool(fail))
