# Certified value of ONE Lorentzian 10j symbol with ten given rational labels.
#   p12=p23=A, p13=P, p14=p15=p34=p35=B, p24=p25=C, p45=E.
#   (2 pi^2)^4 T = 4 pi int_0^inf sinh r sin(P r)/P G(r) dr,   r = d(x_1,x_3),  G(r) = Tr( M N N^t ),
#   M = matrix 4 pi int K_A(x_1,x)K_A(x_3,x) f^C_l f^C_l' Y Y' dx,  N = the same with K_B, K_B and f^C_l f^E_l'.  Centre = midpoint of x_1, x_3.
# The trapezoid rule in r is applied to the exact function G; at each node r_i the program gives G(r_i) with its own error bound:
#  EL  expansion of K(x_1,.), K(x_3,.) cut at q<=Lam      (Hilbert-Schmidt bound)
#  Et  cut of the indices l at L (label C) and Lc (label E) (Hoelder bound with thresholds tC, tE; the cut matrices are banded)
#  Ed  trapezoid rule in d; Er rounding (gamma_n bounds, all special values come from ball arithmetic).
# Global: EQ trapezoid rule in r (strip |Im r|<y<pi), ET nodes r_i > R (size bound).
# Proofs: paper, Section 8 (Theorem 4). Names there: EQ=(D1), ET=(D2), EL=(D3), Et=(D4), Ed and Er=(D5).
# ARITHMETIC. Ball arithmetic (python-flint): f_l, P_l, Y_lm, Gauss nodes and weights; they are then rounded to double precision.
#   Everything else is double precision: sums of products with a proved rounding bound (Er), error bounds with the factor UP=1+1e-9.
#   Assumed: sin, sinh, cosh, tanh, exp, arctan of numpy and math are accurate to 1e-12 (relative). This is not interval arithmetic for the whole computation.
# usage: explicit_symbol.py P A B C E R tol [budget] [only=n,..]  R = number or auto:x (smallest R with tail bound <= x) [cut=x] [step=5]  step in r = 1/step [expect=NEGATIVE|POSITIVE|UNDECIDED]   tol: allowed cut-off error per node, unit 4e-6
import sys, time, math
import numpy as np
from fractions import Fraction as Fr
from flint import arb, ctx
t0=time.time(); PI=math.pi; U=2.0**-53
lab=[Fr(x) for x in sys.argv[1:6]]; P,A,B,C,E=map(float,lab); Rarg=sys.argv[6]; tol=float(sys.argv[7])*1e-4/25
budget='budget' in sys.argv; only=[x[5:] for x in sys.argv if x.startswith('only=')]; only=[int(v) for v in only[0].split(',')] if only else None
scale=[x[4:] for x in sys.argv if x.startswith('cut=')]; scale=float(scale[0]) if scale else 1.   # control: cut-offs multiplied by this
UP=1+1e-9
stp=[x[5:] for x in sys.argv if x.startswith('step=')]; hr=1/Fr(stp[0]) if stp else Fr(1,5); ML=Fr(200)*hr; assert ML.denominator==1; ML=int(ML); NMX=int(14/hr)   # step in r is 1/step, step divides 200
def q2a(x): x=Fr(x); return arb(x.numerator)/arb(x.denominator)
def radial(p,l1,xs,prec):                       # f_0..f_l1 at the points xs (Fractions>0): upward recurrence, balls; returns doubles with relative error < 2^-52 (absolute 1e-60)
    ctx.prec=prec; pp=q2a(p); p2=pp*pp; rt=[(p2+k*k).sqrt() for k in range(l1+2)]; ri=[None]+[1/v for v in rt[1:]]; out=np.zeros((l1+1,len(xs))); rho=np.zeros((l1+1,len(xs)))
    for j,x in enumerate(xs):
        d=q2a(x); sh=d.sinh(); co=d.cosh()/sh; a=(pp*d).sin()/(pp*sh); b=(co*a-(pp*d).cos()/sh)*ri[1]; s=1-a*a
        for l in range(l1+1):
            assert float(a.rad())<=1e-60, 'precision'
            out[l,j]=float(a.mid()); rho[l,j]=max(0.,float(s.mid()))+1e-15
            a,b=b,((2*l+3)*co*b-rt[l+1]*a)*ri[l+2] if l+2<=l1+1 else b; s-=(2*l+3)*a*a
    return out,rho                               # rho[l]= sum_{k>l}(2k+1) f_k^2, upper bound
def th3hi(a,b,x0,x1):                            # upper bound of theta_3(a,b,x) on [x0,x1], x0>0
    t=np.tanh; return PI**2/(2*a*b*x0)*(t(PI/2*(a+b-x0))+t(PI/2*(a-b+x1))+t(PI/2*(b-a+x1))-t(PI/2*(a+b+x0)))+1e-12/x0
def chi(a,b):                                    # norm of the operator with kernel K_a K_b
    if a==b: return PI**3/(2*a*a)*math.tanh(PI*a)**2*UP
    lo=min(a,b); hi=max(a,b); x=np.arange(.5,40,.002)
    small=PI**2/(2*a*b)*math.sinh(PI*a)*math.sinh(PI*b)*math.sinh(PI*.5)/.5/(math.cosh(PI/2*(a+b-.5))*math.cosh(PI/2*max(0,hi-lo-.5))**2*math.cosh(PI/2*(a+b)))
    return max(small,th3hi(a,b,x,x+.002).max(),PI**2/(a*b*40))*UP
g=.005; NC=6000; tl=np.arange(NC)*g
def I2table(a):                                  # upper bound of int K_a(x_1,x)^2 K_a(x_3,x)^2 dx for r = n g
    n0=np.floor(a*tl/PI-.5); n1=np.floor(a*(tl+g)/PI-.5); sm=np.where(n1>n0,1.,np.maximum(np.sin(a*tl)**2,np.sin(a*(tl+g))**2))+1e-14
    w=np.empty(NC); w[1:]=sm[1:]/np.sinh(tl[1:]); w[0]=a*a*g; lo=np.empty(NC); low=np.where(np.floor(a*(tl+g)/PI)>np.floor(a*tl/PI),0.,np.minimum(np.sin(a*tl)**2,np.sin(a*(tl+g))**2)); lo=np.maximum(low-1e-14,0)/np.sinh(tl+g)
    H=np.append(np.cumsum(w[::-1])[::-1]*g,0.)+math.exp(-NC*g)*3; Hl=np.append(np.cumsum(lo[::-1])[::-1]*g,0.)
    def f(n):
        k=np.arange(NC-n-1); m=np.where(k<n,n-1-k,k-n); return UP*2*PI/math.sinh(n*g)/a**4*(np.sum(w[k]*np.maximum(H[m]-Hl[k+1+n],0))*g+3*math.exp(-(2*(NC-n-1)-n)*g))
    return f
chM=chi(C,C); chN=chi(C,E); IA=I2table(A); IB=I2table(B)
wt=lambda r: 4*PI*float(hr)*math.sinh(r)*abs(math.sin(P*r))/P
hs=lambda n:(math.sqrt(chM*IA(ML*n)),math.sqrt(chN*IB(ML*n)))          # bounds of ||M||_2, ||N||_2 at r_n
def Q(r): return 8*PI*(r+1)*math.exp(-r)/(math.sinh(r)*math.tanh(r/2))
def Q0(x): return PI/4*(x+1)*(x**4+4*x**3+12*x*x+24*x+24)/math.sinh(x)**2      # bound of int K_0^2 K_0^2, used for small labels
rr=(NMX+1)*float(hr); QA=min(Q(rr)/A**4,Q0(rr)); QB=min(Q(rr)/B**4,Q0(rr)); ET=UP*4*PI/.25*max(1.,float(hr))*math.sinh(rr)*min(1/P,rr)*math.sqrt(chM*QA)*chN*QB
terms=[wt(n*float(hr))*hs(n)[0]*hs(n)[1]**2*UP for n in range(1,NMX+1)]; I=NMX
if Rarg.startswith('auto:'):
    while I>5 and ET+terms[I-1]<=float(Rarg[5:]): ET+=terms[I-1]; I-=1
else:
    I=int(round(float(Rarg)/float(hr))); ET+=sum(terms[I:])
R=I*float(hr); assert R<=8, 'the closed tails in eta() need r/2 < 6'
# EQ: |G(x+iy)| <= e^{(A+2B)y}/cos^6(y/2) (chi_00 I2_0(x))^{3/2}
xx=np.arange(0,60,.01); x1=xx+.01; I20=np.minimum(2*PI**5/15,PI/4*(x1+1)*(x1**4+4*x1**3+12*x1**2+24*x1+24)/np.maximum(np.sinh(xx),1e-9)**2)
J0=2*UP*(np.sum(np.cosh(x1)*(PI**5/2*I20)**1.5)*.01+1e-6)
EQ=min(4*PI/P*J0*math.exp((P+A+2*B)*y)/math.cos(y/2)**6/math.expm1(2*PI*y/float(hr)) for y in np.arange(1,3.1,.05))*UP
print('labels p12=p23=%s p13=%s p14=p15=p34=p35=%s p24=p25=%s p45=%s'%(lab[1],lab[0],lab[2],lab[3],lab[4]))
for v in ((lab[1],lab[0],lab[2],lab[2]),(lab[1],lab[1],lab[3],lab[3]),(lab[2],lab[2],lab[3],lab[4])): print('  node labels',*v,'strict' if 2*max(v)<sum(v) else 'NOT STRICT')
print('chi %.4f %.4f  J0 %.2e  EQ %.2e  ET(r>%.1f) %.2e  (%.1f s)'%(chM,chN,J0,EQ,R,ET,time.time()-t0),flush=True)
# ---------- cut-offs per node
LQ=125; LT=260; nc=75; dc=.08; cells=[Fr(8*(k+1),100) for k in range(nc)]; ce=np.array([float(v) for v in cells]); c0=ce-dc
PR=2600
FAc,RAc=radial(lab[1],LQ,cells,PR); FBc,RBc=radial(lab[2],LQ,cells,PR)
FCc,RCc=radial(lab[3],LT,cells,PR); FEc,REc=radial(lab[4],LT,cells,PR)
ss=[hr*n/2 for n in range(1,I+1)]; FAs,RAs=radial(lab[1],LQ,ss,PR); FBs,RBs=radial(lab[2],LQ,ss,PR)
print('tables for the bounds (%.1f s)'%(time.time()-t0),flush=True)
def eta(a,Lam,s,rs,Fs,Rc,ch):                    # ||M(W)-M(W^Lam)||_2 <= sqrt(chi) (|| dA B || + || A^Lam dB ||)
    CL=np.sum((2*np.arange(Lam+1)+1)*np.abs(Fs[:Lam+1])); reg=(1+a*a)*np.sinh(ce)**2<=(Lam+1)*(Lam+2)
    h=np.minimum(np.where(reg,Rc[Lam],1.),(2*Lam+3)*(np.where(c0>0,c0/np.sinh(np.maximum(c0,1e-9)),1.))**2)/(2*Lam+3)
    dist=np.maximum(np.maximum(c0-s,s-ce),0); Bs=np.minimum(1,1/np.maximum(a*np.sinh(dist),1e-9)); Bs=np.minimum(Bs,np.where(dist>0,dist/np.sinh(np.maximum(dist,1e-9)),1.)); rl=np.where(reg,Rc[Lam],1.)
    As=np.minimum(np.minimum(1,Bs+np.sqrt(rs*rl)),CL*np.where(c0>0,c0/np.sinh(np.maximum(c0,1e-9)),1.))
    D=ce[-1]; tail=(D**4+2*D**3+3*D*D+3*D+1.5)*2.01*math.exp(-2*D)*CL*CL; tb=min((D*D+D+.5)/2/a**2,D**4/2+D**3+1.5*D*D+1.5*D+.75)*1.01/((1-math.exp(-2*(D-s)))*.5*math.exp(-s))**2*math.exp(-2*D)
    e1=math.sqrt(4*PI*rs*(np.sum(np.sinh(ce)**2*Bs**2*h)*dc+tb*4)); e2=math.sqrt(4*PI*rs*(np.sum(np.sinh(ce)**2*As**2*h)*dc+tail)); return UP*math.sqrt(ch)*(e1+e2),CL
lt=np.arange(LT+1); ll=np.arange(1,LT+4001.)
def sfar(c):                                     # sum_{l>t} S_l^3/(2l+1)^2 for t=0..LT, S_l <= arctan(c/l)/c <= 1/l
    v=(np.arctan(c/ll)/c)**3/(2*ll+1)**2; return (np.cumsum(v[::-1])[::-1]+1/(16*(LT+4000.)**4))[:LT+1]
SF={0:sfar(C),1:sfar(E)}
dk=np.arange(0,40,.5); sk=np.where(dk>0,np.minimum(1.,np.where(dk>.5,4*(dk*dk+dk+.5)/2*np.exp(-2*dk)/(1-np.exp(-2*np.maximum(dk,.5)))**2,1.)),1.)   # >= int over the shell [dk,dk+1/2] of (d/sinh d)^2 (trivially <= 1/2; for dk>1/2 the integral up to infinity)
l1=ll[:1500]; TK=np.array([(np.cumsum(((2*l1+1)*np.minimum(1/(l1*(2*l1+1)),v)**3)[::-1])[::-1]+min(1/(16*1500.**4),v/(4*1500.**2)))[:LT+1]**(1/3) for v in sk])          # (sum_{l>t}(2l+1) (int over the shell of f_l^2)^3)^(1/3)
def gfun(a,c,s,Rc,e):                            # for all t: bound of || Q M^{cc}(|W|) Q ||_3, Q = projection on l>t
    Wm=min(1,1/(a*math.sinh(s)),s/math.sinh(s)); sh2=np.sinh(c0)**2-math.sinh(s)**2; Wm=np.minimum(Wm,np.where(sh2>0,np.minimum(1/a**2,(ce+s)**2)/np.maximum(sh2,1e-9),9.))
    near=np.cumsum(4*PI*np.sinh(ce)**2*Wm*Rc[:LT+1],axis=1)*dc; ok=((1+c*c)*np.sinh(ce)**2<=((lt+1.)*(lt+2))[:,None])&(ce>s+.05)
    k0=np.minimum((ce/.5).astype(int),len(dk)-1); sh=(np.minimum(dk+.5+s,1/a)**2)[:,None]*TK; shc=np.cumsum(sh[::-1],axis=0)[::-1]+1e-6      # shells [dk,dk+1/2], |W| sinh^2 d <= kappa min(1/a^2,(d+s)^2)
    far=4*PI*np.minimum(SF[e][:,None]**(1/3)/a/a,shc[k0].T)/np.where(ce>s+.05,1-(math.sinh(s)/np.sinh(ce))**2,1.); return UP*np.min(np.where(ok,near+far,np.inf),axis=1)      # inf: no admissible d_0, no bound
plan=[]; Etot=0
for n in range(1,I+1):
    r=n*float(hr); s=r/2; w=wt(r); m2,mn=hs(n); al=tol/max(w,1e-9); j=n-1
    for LA in range(4,LQ):
        e2,CA=eta(A,LA,s,RAs[LA,j],FAs[:,j],RAc,chM)
        if e2*mn*mn<al*.15: break
    for LB in range(4,LQ):
        en,CB=eta(B,LB,s,RBs[LB,j],FBs[:,j],RBc,chN)
        if (m2+e2)*(2*mn+en)*en<al*.35: break
    best=None; gM=gfun(A,C,s,RCc,0)+e2; gC=gfun(B,C,s,RCc,0); gE=gfun(B,E,s,REc,1)
    EE=2*gM[:,None]*(np.sqrt(gC[:,None]*gE[None,:])+en)**2; adm=(EE<al*.5)&(gM[:,None]<8)&(gC[:,None]<8.9)&(gE[None,:]<8.9)
    LL=np.maximum(lt[None,:]+2*LB,lt[:,None]+2*LA); KK=np.maximum(lt[:,None]+2*LB,lt[None,:]); cost=np.where(adm,LL.astype(float)**2*KK,1e30); k=np.unravel_index(np.argmin(cost),cost.shape)
    if cost[k]<1e29: best=(0,int(LL[k]),int(KK[k]),int(k[0]),int(k[1]),float(EE[k]))
    if best is None: print('RESULT no cut found at r=%.3f, no statement'%r); sys.exit(2)
    _,L,Lc,tC,tE,et=best
    if scale!=1: LA,LB,L,Lc=[max(3,int(v*scale)) for v in (LA,LB,L,Lc)]
    e2,CA=eta(A,LA,s,RAs[LA,j],FAs[:,j],RAc,chM); en,CB=eta(B,LB,s,RBs[LB,j],FBs[:,j],RBc,chN); el=e2*mn*mn+(m2+e2)*(2*mn+en)*en   # final values, from the cut-offs that are used
    tC=min(L-2*LA,Lc-2*LB); tE=min(L-2*LB,Lc); et=math.inf
    if tC>=0 and tE>=0: et=2*(gfun(A,C,s,RCc,0)[tC]+e2)*(math.sqrt(gfun(B,C,s,RCc,0)[tC]*gfun(B,E,s,REc,1)[tE])+en)**2
    plan.append((n,LA,LB,L,Lc,CA,CB,el+et,m2,mn)); Etot+=w*(el+et)
    if budget: print('r=%.1f w=%.2e |M||N|^2<=%.2e Lam=%d,%d L=%d Lc=%d (t %d %d) w*EL %.1e w*Et %.1e'%(r,w,m2*mn*mn,LA,LB,L,Lc,tC,tE,w*el,w*et),flush=True)
print('budget: EL+Et %.2e  (%.1f s)'%(Etot,time.time()-t0),flush=True)
if budget: sys.exit()
# ---------- matrices
hd=Fr(1,8); Dm=20; ds=[hd*k for k in range(1,Dm*8+1)]; d=np.array([float(v) for v in ds]); LAm=max(v[1] for v in plan); LBm=max(v[2] for v in plan); Lm=max(v[3] for v in plan); Lcm=max(v[4] for v in plan)
FA,_=radial(lab[1],LAm,ds,PR); FB,_=radial(lab[2],LBm,ds,PR); FC,_=radial(lab[3],Lm,ds,PR); FE,_=radial(lab[4],Lcm,ds,PR)
ctx.prec=200+3*max(Lm,Lcm); ng=2*((2*max(LAm+Lm,LBm+(Lm+Lcm)//2+1)+4)//4+1); xs=[arb.legendre_p_root(ng,k,weight=True) for k in range(ng//2)]; ni=len(xs)
Lx=max(Lm,Lcm); Y=np.zeros((Lx+1,Lx+1,ni)); gw=np.array([float(w) for x,w in xs]); rt=[arb(k).sqrt() for k in range(4*Lx*Lx+5)] if Lx<30 else None
Pl=np.zeros((max(LAm,LBm)+1,ni)); X=[x for x,w in xs]
for k,x in enumerate(X):
    a,b=arb(1),x
    for l in range(Pl.shape[0]): Pl[l,k]=float(a.mid()); a,b=b,((2*l+3)*x*b-(l+1)*a)/(l+2)
sn=[(1-x*x).sqrt() for x in X]; pmm=[(1/(4*arb.pi())).sqrt() for _ in X]; brad=0.
for m in range(Lx+1):
    if m: q=(arb(2*m+1)/(2*m)).sqrt(); pmm=[v*q*z for v,z in zip(pmm,sn)]
    al=[(arb(4*l*l-1)/(l*l-m*m)).sqrt() for l in range(m+1,Lx+1)]; q3=arb(2*m+3).sqrt()
    be=[(arb((l-1)**2-m*m)/(4*(l-1)**2-1)).sqrt() for l in range(m+1,Lx+1)]
    for k,x in enumerate(X):
        a=pmm[k]; Y[m,m,k]=float(a.mid()); b=arb(0)
        for l in range(m+1,Lx+1): a,b=al[l-m-1]*(x*a-be[l-m-1]*b),a; Y[m,l,k]=float(a.mid())
        brad=max(brad,float(a.rad()))
assert brad<1e-30
print('tables: %d nodes in d, %d in the angle, L<=%d (%.1f s)'%(len(ds),2*ni,Lx,time.time()-t0),flush=True)
om=float(hd)*np.sinh(d)**2*4*PI
x4=UP*(2*PI**4/30+2*np.sum(1/np.maximum(np.sinh(np.arange(0,30,.001))/np.maximum(np.arange(0,30,.001),1e-9),1.)**4)*.001+1e-6)   # int x^4 cosh^2/sinh^4 = int x^4/sinh^2 + int x^4/sinh^4
def build(Lam,Fs,F,a,G1,L1,c1,G2,L2,c2,CL):      # all m-blocks of 4 pi int W^Lam f_l f_l' Y Y', and a bound of the Hilbert-Schmidt norm of the error
    q=(2*np.arange(Lam+1)+1)*Fs[:Lam+1]; a1=(q[:,None]*F[:Lam+1]).T; even=a1@Pl[:Lam+1]; sg=(-1.)**np.arange(Lam+1); odd=(a1*sg)@Pl[:Lam+1]; W=even*odd     # W(d_k,t_i)=A(t)A(-t)
    at=np.abs(a1).sum(1)**2; out=[]
    for par in (0,1):
        A1=G1[par:L1+1:2]; A2=G2[par:L2+1:2]; FF=(A1[:,None,:]*A2[None,:,:]*om).reshape(len(A1)*len(A2),-1)
        out.append((FF@W).reshape(len(A1),len(A2),ni)*(4*PI*gw))      # 2 (half of the nodes) * 2 pi (azimuth)
    K=2*(Lam+10)+len(d)+ni+60; gam=2*K*U; b1=np.sum(om*at*G1[:L1+1]**2); b2=np.sum(om*at*G2[:L2+1]**2); er=gam*math.sqrt(b1*b2)*math.sqrt(2*(min(L1,L2)+1))
    ed=min(4*PI*CL*CL*math.exp((2*a+c1+c2)*y)/math.cos(y)**4*x4/math.expm1(2*PI*y/float(hd)) for y in (.8,.9,1.,1.1,1.2,1.3,1.4))
    D=float(Dm); ed+=4*PI*CL*CL*4.1*(D**4/2+D**3+1.5*D*D+1.5*D+.75)*math.exp(-2*D)*1.5
    return out,UP*(er+1e-20+ed*math.sqrt(2*(min(L1,L2)+1)*(L1+1)*(L2+1)))
S=0.; Err=0.
for n,LA,LB,L,Lc,CA,CB,ec,m2,mn in plan:
    if only and n not in only: continue
    j=n-1; r=n*float(hr); w=4*PI*float(hr)*math.sinh(r)*math.sin(P*r)/P
    VM,dM=build(LA,FAs[:,j],FA,A,FC,L,C,FC,L,C,CA); VN,dN=build(LB,FBs[:,j],FB,B,FC,L,C,FE,Lc,E,CB); G=0.; hM=hN=0.; sab=0.
    for m in range(L+1):
        for par in (0,1):
            i1=(m+1-par)//2; y1=Y[m,par:L+1:2][i1:]; y2=Y[m,par:Lc+1:2][i1:]; f=2 if m else 1
            if len(y1)==0: continue
            Mm=np.einsum('ijk,ik,jk->ij',VM[par][i1:,i1:],y1,y1); hM+=f*np.sum(Mm*Mm)
            if len(y2)==0: continue
            Nm=np.einsum('ijk,ik,jk->ij',VN[par][i1:,i1:],y1,y2); hN+=f*np.sum(Nm*Nm); G+=f*np.sum((Mm@Nm)*Nm)
    hM=math.sqrt(hM)*UP; hN=math.sqrt(hN)*UP; er=dM*hN**2+(hM+dM)*(2*hN*dN+dN**2)+4*(L+Lc+50)*U*hM*hN*hN
    S+=w*G; Err+=abs(w)*(ec+er)*UP; print('r=%.1f G=%.6e +- %.1e (cut) %.1e (quadrature, rounding)  ||M||_2 %.4f <= %.4f ||N||_2 %.5f <= %.5f  sum %.6e  (%.1f s)'%(r,G,ec,er,hM,m2,hN,mn,S,time.time()-t0),flush=True)
tot=Err+EQ+ET+1e-12; Z=P*A**2*B**4*C**2*E; N4=(2*PI*PI)**4
print('(2 pi^2)^4 T = %.6e, error at most: cuts %.2e, r step %.2e, r tail %.2e, sum %.2e'%(S,Err,EQ,ET,tot))
print('VALUE %.10e %.10e'%(S-tot-1e-9*abs(S-tot),S+tot+1e-9*abs(S+tot))); print('T in [%.4e, %.4e]   Z in [%.3f, %.3f]'%((S-tot)/N4*(1+1e-12),(S+tot)/N4,(S-tot)*Z,(S+tot)*Z))
v='NEGATIVE' if S+tot<0 else ('POSITIVE' if S-tot>0 else 'UNDECIDED')
if only: v='PARTIAL RUN, no statement'
print('RESULT 10j symbol p12=%s p13=%s p14=%s p15=%s p23=%s p24=%s p25=%s p34=%s p35=%s p45=%s: %s (%.0f s)'%(lab[1],lab[0],lab[2],lab[2],lab[1],lab[3],lab[3],lab[2],lab[2],lab[4],v,time.time()-t0))
want=[x[7:] for x in sys.argv if x.startswith('expect=')]; sys.exit(1 if want and want[0]!=v else 0)
