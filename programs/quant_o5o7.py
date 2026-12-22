"""Flux quantisation, O5/O7: constants and bounds in interval arithmetic. The certified digits of the paper are taken with error 1e-12.
Units 2 pi l_s = 1 unless said; chi = |orbifold Euler number|; E = sum of 1/m over the cone points of even order m."""
from mpmath import iv,mp; from fractions import Fraction as Fr; import sys; sys.path.insert(0,'.')
from points import M57
iv.dps=30; iv.sinh=lambda z:(iv.exp(z)-iv.exp(-z))/2; e=iv.mpf('1e-12'); P,Q,R,b,k,ph,h1,h2,a,c,t5,t7=[iv.mpf(s)+iv.mpf([-1,1])*e for s in M57]; pi=iv.pi; sq=iv.sqrt
s=lambda x,n=10: '[%s, %s]'%(mp.nstr(mp.mpf(x.a),n),mp.nstr(mp.mpf(x.b),n))
C=2*pi*ph/sq(P*R); C2=2*pi*t7/(Q*sq(P*R)); print('C=2 pi phi/sqrt(PR)',s(C),' from t7',s(C2))
print('g_s>=C/24 (surface groups)',s(C/24),'  g_s>=C/168 (all)',s(C/168),'  pentagon n=8',s(C/8),' next lattices n<=120:',s(C/120))
k0=2*abs(R)*sq(-P*Q)/(4*pi**2*pi*t5); print('kappa0: 1/Lam=kappa0 g_s (L1/chi1)(E2/chi2)(2 pi l_s)^2',s(k0))
y=iv.mpf('1.9150080481545'); m=y**2/iv.sinh(y); print('max y^2/sinh y ~',s(m))
d2=k0*3*2*pi*16*iv.mpf('1.10466')/(-P*Q); print('D/(sqrt(g_s) l_s) <=',s(2*pi*sq(d2)),'  D/sqrt(Lam)/(g_s l_s^2) <=',s(k0*3*8*pi/sq(-P*Q)*4*pi**2))
print('fibre loops: 2pi/sqrt(PR)=',s(2*pi/sq(P*R)),' 2pi/k=',s(2*pi/k))
hs=ph*0+h1/P; print('H=-s d(e23), s=h1/P=h2/b',s(hs),s(h2/b)); print('Page F3: a e156+(c+s phi)e234, d=t5 e3456:',s(a*R-b*(c+hs*ph)),'t5',s(t5))
def ex(nm,gs,Lr,Er,l1,rot): 
    L=2*pi*sq(k0*gs*Lr*Er); print('%-22s g_s=%.4f 1/sqrt(Lam)=%.4f l_s  geodesic loop %.4f l_s  fibre e4 loop %.4f l_s  R6=%.3f/l_s^2'%(nm,mp.mpf(gs.mid),mp.mpf(L.mid),mp.mpf((l1/sq(-P*Q)*L).mid),mp.mpf((rot/sq(P*R)*L).mid),-25.97798/mp.mpf(L.mid)**2))
ac=lambda x: iv.log(x+sq(x*x-1)); f=(1+sq(iv.mpf(5)))/2; side=ac(f)      # right-angled pentagon side: cosh a=golden ratio
ex('pentagon g1=g2=5',C/8,8*4*side/8,iv.mpf(1),4*side,2*pi)
ex('g1=g2=2 regular hexagon',C/24,2*3*2*ac(iv.mpf(2))/2,iv.mpf(3),2*ac(iv.mpf(2)),2*pi)
u,v=iv.cos(pi/7),iv.sin(pi/7); per=ac(iv.cos(pi/3)/v)+ac(u/iv.sin(pi/3))+ac(iv.cos(pi/3)/iv.sin(pi/3)*u/v); l237=2*ac((1+2*iv.cos(2*pi/7))/2)
print('(2,3,7) perimeter',s(per,7),' shortest translation',s(l237,7)); ex('(2,3,7) x (2,3,7)',C/168,2*per*42,iv.mpf(21),l237,2*pi/7)
from itertools import combinations_with_replacement as cwr
best={}
for r,top in((3,60),(4,16)):                                  # only ratios above 5 are kept
    for o in cwr(range(2,top),r):
        x=r-2-sum(1/m for m in o)
        if x>1e-9 and sum(1/m for m in o if m%2==0)/x>5: best[o]=sum(Fr(1,m) for m in o if m%2==0)/(r-2-sum(Fr(1,m) for m in o))
print('largest E/|chi|:',[(k_,str(r)) for k_,r in sorted(best.items(),key=lambda z:-z[1])[:6]])
print('surface groups (g,h,N7=2g+2-4h,n=8 N7/(2g-2)):',[(g,h,2*g+2-4*h,str(Fr(8*(2*g+2-4*h),2*g-2))) for g in range(2,7) for h in range(0,(g+1)//2+1) if 2*g+2-4*h>0])
d7=C/14; ex('(2,3,7)^2, 11 D7',d7,2*per*42,iv.mpf(21),l237,2*pi/7)
Lb=2*pi*sq(k0*iv.mpf('0.1')*2*per*42*21); print('g_s<=0.1: 1/sqrt(Lam) <=',s(Lb,6),'l_s, |R6| l_s^2 >=',s(iv.mpf('25.97798')/Lb**2,5))
print('RESULT g_s >= C/24 =',mp.nstr(mp.mpf((C/24).a),7),'(surface groups), C/168 =',mp.nstr(mp.mpf((C/168).a),7),'(all lattices)')
