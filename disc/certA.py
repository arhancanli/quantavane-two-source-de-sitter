# COMPUTER certificate, program A (ball arithmetic, python-flint). Usage: certA.py g1 g2   (rationals; q(v)=1+g1(v-3/2)+g2(v-3/2)^2)
# F(W) = -(sqrt6/4) g(Z), W = Z/(4 sqrt C), C=pi/24. Series at W=0 (NOTES section 2):
#  F = (sqrt(pi)/2) W - sum_{k>=2} W^k G_k [ q_k (psi(k+1)+psi(k-1)-psi(1+k/2)/2 - ln W) - q'_k/2 ],  G_k = Gamma(1+k/2)/(k!(k-2)!), q_k=q(1+k/2)
# Large W: |F-q(1)+12 q(0)/W^2| <= Lam3/|W|^3 on |arg W|<=pi.  Output: number of zeros of F in the cut plane without 0, cut sides included.
import resource,sys; resource.setrlimit(resource.RLIMIT_CPU,(int(sys.argv[3]) if len(sys.argv)>3 else 60,)*2)
from flint import arb,acb,arb_poly,fmpq,ctx
ctx.prec=200
def R(s): a=s.split('/'); return fmpq(int(a[0]),int(a[1]) if len(a)>1 else 1)
g1,g2=R(sys.argv[1]),R(sys.argv[2]); q=lambda v:1+g1*(v-fmpq(3,2))+g2*(v-fmpq(3,2))**2; dq=lambda v:g1+2*g2*(v-fmpq(3,2))
pi=arb.pi(); K=170; y0=arb(1)/100; Y=arb(100); NB=1200
G=[None,None]; 
for k in range(2,K+2): G.append(arb(fmpq(k+2,2)).gamma()/(arb(k+1).gamma()*arb(k-1).gamma()))
psi=lambda x:arb(x).digamma()
U=[arb(0),-pi.sqrt()/2]; V=[arb(0),arb(0)]
for k in range(2,K+1):
    v=fmpq(k+2,2); s=(-1)**k
    U.append(-s*G[k]*(arb(q(v))*(psi(k+1)+psi(k-1)-psi(v)/2)-arb(dq(v))/2)); V.append(s*G[k]*arb(q(v)))
U=arb_poly(U); V=arb_poly(V)
def brk(k,L): return (1+abs(arb(g1))*(k+1)/2+abs(arb(g2))*k*(k+2)/2)*(k+4+L)       # >= |q_k|(|psi terms|+pi+L)+|q'_k|/2 for k>=2
# tail k>K for y0<=y<=Y: ratio of consecutive bounds <= Y sqrt(1+k/2)/(k^2-1)*((k+1)/k)^3*... < 1/2
rat=Y*(arb(1)+arb(K+1)/2).sqrt()/((K+1)**2-1)*2; assert rat<arb(1)/2
tail=2*Y**(K+1)*G[K+1]*brk(K+1,abs(y0.log())+Y.log()); eps=arb(0,tail.upper()); 
def Fpt(y): vv=V(y); return acb(U(y)+y.log()*vv+eps, pi*vv+eps)
# small W: |F/((sqrt pi/2)W)-1| <= sum y0^(k-1) G_k brk /(sqrt pi/2) for |W|<=y0, |arg W|<=pi
sm=sum((y0**(k-1)*G[k]*brk(k,abs(y0.log())) for k in range(2,K+1)),arb(0))/(pi.sqrt()/2); assert sm<1
# Lam3 = (1/pi) int_0^inf |Gamma(5+i t)Gamma(3+i t)Gamma(-1/2-i t/2) q(-1/2-i t/2)| e^{pi t} dt, closed forms for the moduli
def f3(t):
    a=2*pi*t/(1-(-2*pi*t).exp()) if t>arb(0.01) else 2*pi*t.union(arb(0)) +arb(1).union(arb(3))*1   # |Gamma(1+it)|^2 e^{pi t}= 2 pi t/(1-e^{-2 pi t}) in [1,1+2 pi t]
    p=((1+t*t)*(4+t*t)*((9+t*t)*(16+t*t)).sqrt()); g=(2*pi*(-pi*t/2).exp()/(1+(-pi*t).exp())).sqrt()/((1+t*t).sqrt()/2)
    z=acb(-2,-t/2); return a*p*g*abs(1+arb(g1)*z+arb(g2)*z*z)
n=1600; T=arb(80); hh=T/n; S=arb(0)
for i in range(n): S+=f3(arb((arb(2*i+1)*hh/2).mid(),(hh*arb(0.51)).upper()))*hh
c0=(2*pi)*24*2*(2*pi).sqrt()*2*(1+2*abs(arb(g1))+4*abs(arb(g2)))                   # integrand <= c0 (1+t)^9 e^{-pi t/4}, t>=80
S+=c0*(1+T)**9*(-pi*T/4).exp()/(pi/4-arb(9)/(1+T)); Lam3=S/pi
big=12*abs(arb(q(fmpq(0))))/Y**2+Lam3/Y**3; q1=arb(q(fmpq(1))); assert q1>0 and big<q1
# boxes on the upper side of the cut, W=-y+i0
r=(Y/y0).log()/NB; ys=[(y0*(r*i).exp()).mid() for i in range(NB+1)]; ys=[arb(y) for y in ys]; F0=Fpt(ys[0]); tot=arb(0); mrg=None; x1=ys[0]; Fs=F0
for i in range(NB):
    a,b=ys[i],ys[i+1]; m=arb(((a+b)/2).mid()); rad=((b-a)*arb(0.5001)).upper(); H=arb_poly([m,1]); h=arb(0,rad); box=m+h
    if i%1==0: UU=U(H); VV=V(H)
    vv=VV(h); B=acb(UU(h)+box.log()*vv+eps,pi*vv+eps); assert (B/Fs).real>0,("box",i,a,B)
    w=abs(B).lower()/min(float(a)*0.8862,float(q1.mid())); mrg=w if mrg is None or w<mrg else mrg
    Fe=Fpt(b); tot+=(Fe/Fs).arg(); Fs=Fe
assert Fs.real>0 and (-F0).real>0
N=(-tot-(-F0).arg()+Fs.arg())/pi-1
print("q1,q0",q(fmpq(1)),q(fmpq(0)),"small",sm.str(5),"tail",tail.str(3),"Lam3",Lam3.str(6),"big/q1",(big/q1).str(5)); print("zeros N =",N.str(12),"unique integer",N.unique_fmpz(),"boxes",NB,"smallest |F|/min(.886y,q1) >=",mrg.str(5) if hasattr(mrg,'str') else mrg)
if __name__=="__main__":
    for y in ("0.1","1","5","20","60"): z=Fpt(arb(y)); print("F(-%s+i0)="%y,z.real.str(15,radius=False),z.imag.str(15,radius=False))
