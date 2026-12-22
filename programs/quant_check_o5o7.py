"""Flux quantisation, O5/O7, second program: coupling from Stokes and from volumes, the charge convention of arXiv:2005.12930, cone-point signatures,
sizes for products of triangle groups, and the example with D7-branes. Plain floating point; shares nothing with quant_o5o7.py but the printed numbers."""
from math import *
from fractions import Fraction as F
P,Q,R,b,k,ph=-1.546207539945,1.287301010675,-4.502956890457,-4.240549304606,0.471637011070,5.782827260561
h1,h2,a,c,t5,t7=-1.606646697505,-4.406306632295,-3.887258136187,3.660730091989,58.508572372156,7.444239377079
# (i) frame -> X normalisation: check [e1,e4]=P e3 etc. with e1=x1 X1, e3=x3 X2, e4=x4 X0
x1,x3,x4=sqrt(-P*Q),sqrt(-Q*R),sqrt(P*R)
print('bracket check (should be 0):',x1*x4*(-1)-P*x3, x4*x3*(-1)-R*x1, x3*x1*(+1)-Q*x4,'  second factor:',2*(-1)-b*k)
# (ii) Stokes: n=(8N7-ND7)/chi per generic fibre; <F1(e4)>=n/(fibre length); equals lam*phi/g_s
C1=ph*2*pi/x4
# volumes: t7 lam^2 = g_s*8*N7*vol(Z)/vol(M) with vol(US)=4 pi^2 chi/(x1 x3 x4)
chi,N=8,8; vol=4*pi**2*chi/(x1*x3*x4); gs=t7*vol/(8*N*2*pi/x4)
print('C Stokes %.7f  C volumes %.7f'%(C1,gs*8*N/chi),'  C/24 %.5f C/168 %.5f; literature reading (2^(p-5) per plane on the cover): g_s=%.4f/n'%(C1/24,C1/168,2*C1))
k0=2*abs(R)*x1/(4*pi**3*t5); vol2=4*pi**2/(k*2)
print('kappa0 formula %.11f  direct %.11f'%(k0,2*(1/x1)*(2*pi/k)/(4*pi**2/(x1*x3*x4))/vol2/t5))
m=max(y*y/sinh(y) for y in[i*1e-4 for i in range(1,60000)]); print('max y^2/sinh %.6f, D/(sqrt gs ls)=%.4f, D L/(gs ls^2)=%.4f, radius D/2pi at g_s=1: %.3f l_s'%(m,2*pi*sqrt(16*m*k0*6*pi/x1**2),4*6*pi*k0*4*pi**2/x1,sqrt(16*m*k0*6*pi/x1**2)))
# surface groups: N7=2g+2-4h
print('max n over surface groups',max((F(8*(2*g+2-4*h),2*g-2),g,h) for g in range(2,60) for h in range(0,30) if 2*g+2-4*h>0),' n>=14 for (g,h):',[(g,h) for g in range(2,60) for h in range(30) if 2*g+2-4*h>0 and F(8*(2*g+2-4*h),2*g-2)>=14])
# E/chi over signatures (own enumeration, up to 6 cone points, genus 0 and 1)
def sig(npt,mx,lo=2):
    if npt==0: yield (); return
    for i in range(lo,mx+1):
        for r in sig(npt-1,mx,i): yield (i,)+r
best=[]
for h,npt,mx in((0,3,60),(0,4,16),(0,5,9),(0,6,6),(1,1,40),(1,2,12)):
    B=max((sum(F(1,m) for m in s if m%2==0)/x,s) for s in sig(npt,mx) for x in[2*h-2+sum(1-F(1,m) for m in s)] if x>0); best.append((h,npt,str(B[0]),B[1]))
print('max E/chi by (h, number of cone points):',best)
# sizes: triangle x triangle, D7-branes allowed (so g_s free above the minimum): L/(sqrt(gs) ls)=2 pi sqrt(k0 X1 X2), upper bound for the shortest loop
def tri(p,q,r):
    A,B_,G=pi/p,pi/q,pi/r; s=lambda x,y,z: acosh((cos(x)+cos(y)*cos(z))/(sin(y)*sin(z)))
    a_,b_,c_=s(A,B_,G),s(B_,A,G),s(G,A,B_); x=float(1-F(1,p)-F(1,q)-F(1,r))
    rot=lambda t:(cos(t/2),-sin(t/2),sin(t/2),cos(t/2)); mul=lambda M,N:(M[0]*N[0]+M[1]*N[2],M[0]*N[1]+M[1]*N[3],M[2]*N[0]+M[3]*N[2],M[2]*N[1]+M[3]*N[3])
    d=c_; T=(exp(d/2),0,0,exp(-d/2)); Ti=(exp(-d/2),0,0,exp(d/2)); g=rot(2*A); h=mul(mul(T,rot(2*B_)),Ti); gi=(g[3],-g[1],-g[2],g[0]); hi=(h[3],-h[1],-h[2],h[0])
    best=99; L=[(1,0,0,1)]
    for _ in range(6):
        L=[mul(M,z) for M in L for z in(g,gi,h,hi)]; 
        if len(L)>1500: L=list({tuple(round(u,7) for u in M):M for M in L}.values())
        best=min([best]+[2*acosh(abs(M[0]+M[3])/2) for M in L if abs(M[0]+M[3])>2+1e-7])
    return x,a_+b_+c_,best
T={}
for s in sig(3,14):
    if sum(F(1,m) for m in s)<1 and any(m%2==0 for m in s) and s[0]<=6:
        x,per,l=tri(*s); E=sum(1/m for m in s if m%2==0); T[s]=(2*per/x,E/x,min(2*pi/(max(s)*x4),l/x1),min(2*pi/(max(s)*k),l/sqrt(2)),l)
print('triangle groups',len(T),'; (2,3,7): L1/chi %.3f, E/chi %.1f, systole %.6f'%(T[2,3,7][0],T[2,3,7][1],T[2,3,7][4]))
r=sorted(((2*pi*sqrt(k0*u[0]*v[1])*min(u[2],v[3]),2*pi*sqrt(k0*u[0]*v[1]),s,w) for s,u in T.items() for w,v in T.items()),reverse=True)
print('largest (shortest loop)/(sqrt(g_s) l_s), with L/(sqrt(g_s) l_s):',[(round(z[0],3),round(z[1],2),z[2],z[3]) for z in r[:4]]); z=max(r,key=lambda z:z[1]); print('largest L/(sqrt(g_s) l_s):',z)
u=T[2,3,7]; L=2*pi*sqrt(k0*u[0]*u[1]*C1/14); print('(2,3,7)^2 with 11 D7 on the order-3 fibre: n=168-154=14, g_s=%.4f, Lam^-1/2=%.2f l_s, |R6|=%.3f/l_s^2, loops: fibre/7 %.2f, geodesic %.2f %.2f l_s'%(C1/14,L,25.97798/L**2,2*pi/7/x4*L,u[4]/x1*L,u[4]/sqrt(2)*L))
print('RESULT done')
