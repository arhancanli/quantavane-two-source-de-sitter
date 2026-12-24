# Certified enclosures of g(p) = p^10 (2 pi^2)^4 T(p,...,p) and of g'(p): all ten labels equal to p.
#   (2 pi^2)^4 T = (4 pi/p) int_0^inf sinh r sin(p r) G(r) dr,  G = Tr M^3,  M = 4 pi int K_p(x_1,.)K_p(x_3,.) f_l f_l' Y Y' dx, centre = midpoint.
#   g' : by the symmetry of the complete graph dT/dp = 10 * (derivative in the label p_13), so g' needs the same numbers G(r).
# Everything below is scaled: M stands for p^3 M, F = p^12 (2 pi^2)^4 T = p^2 g.   Letters (E1)..(E7): see the proof (CLAIM.md, Section 2).
# (E1) trapezoid rule in r; (E2) nodes r>R1: |G| <= HS(r)^3; (E3) cut l<=L by the exact Hilbert-Schmidt norm HS(r); (E4) rule in d; (E5) rule in the angle;
# (E6) rounding; (E7) library functions: the computed K_p(x_1,x) is assumed to differ from the true value by at most 2e-12 d/sinh d.
# Ball arithmetic (python-flint): f_l, Y_lm, Gauss nodes, and the numbers B_q. Sums of products: double precision with proved rounding bounds.
# usage: equal_large.py p [p2 p3 ...] [beta=..] [alpha=..] [R1=..]   (p rational; cut-offs L = beta p + alpha p sinh(r/2) + 20 for the nodes r <= R1; they change only the size of the error)      output lines: VALUE p g_mid g_err g'_mid g'_err
import sys, os, math, time, ctypes, subprocess, tempfile
import numpy as np
from fractions import Fraction as Fr
from flint import arb, ctx
PI=math.pi; U=2.0**-53; UP=1+1e-9; EPSK=2e-12
opt=dict(a.split('=') for a in sys.argv[1:] if '=' in a); plist=[Fr(a) for a in sys.argv[1:] if '=' not in a]
QUIET='quiet' in opt
def cutpar(p): return [float(opt.get(k,v)) for k,v in zip(('beta','alpha','R1'),(2.,1.2,3.2) if p<20 else (2.,.6,3.2))]
here=os.path.dirname(os.path.abspath(__file__)); tmp=tempfile.mkdtemp(); so=os.path.join(tmp,'kern.so')
subprocess.run(['cc','-O3','-march=native','-ffp-contract=off','-shared','-fPIC','-o',so,os.path.join(here,'kern.c')],check=True)
K=ctypes.CDLL(so); dp=np.ctypeslib.ndpointer(dtype=np.float64,flags='C'); ip=np.ctypeslib.ndpointer(dtype=np.int32,flags='C'); K.proj.argtypes=[ctypes.c_int,ctypes.c_int,dp,ip,ip,dp,dp]
def q2a(x): x=Fr(x); return arb(x.numerator)/arb(x.denominator)
def radial(p,lmax,xs):
    # f_0..f_lmax at xs (balls, upward recurrence); stops where rho_l = 1-sum_{k<=l}(2k+1)f_k^2 < 1e-40 and puts 0 there (true values are then below 1e-20)
    ctx.prec=260+int(1.35*lmax); pp=q2a(p); p2=pp*pp; rt=[(p2+k*k).sqrt() for k in range(lmax+2)]; ri=[None]+[1/v for v in rt[1:]]; out=np.zeros((lmax+1,len(xs))); rho=np.zeros((lmax+1,len(xs)))
    for j,x in enumerate(xs):
        d=q2a(x); sh=d.sinh(); co=d.cosh()/sh; a=(pp*d).sin()/(pp*sh); b=(co*a-(pp*d).cos()/sh)*ri[1]; s=1-a*a
        for l in range(lmax+1):
            assert float(a.rad())<=1e-30, 'precision'
            out[l,j]=float(a.mid()); rho[l,j]=max(0.,float(s.mid()))+1e-38
            if s<1e-40: rho[l:,j]=1.1e-38; break
            a,b=b,((2*l+3)*co*b-rt[l+1]*a)*ri[l+2] if l+2<=lmax+1 else b; s-=(2*l+3)*a*a
    return out,rho
def tabB(p,Q):
    # upper bounds (common error eB) of p^6 B_q, q=0..Q; B_q = int_0^inf lam^2/(2 pi^2) theta_3(p,p,lam) alpha_q(lam)^2 dlam
    # recurrence in difference form (balls grow much less): c_q = q s_q s'_q, D_q = c_q(alpha_q-alpha_{q-1}), D_{q+1} = D_q - V_q alpha_q, V_q = c_{q+1}+c_q-(2q+1)(1+lam^2+2q(q+1))/2
    pf=float(p); ctx.prec=280+int(1.7*pf+1.7*pf*math.log2(max(2.,Q/pf))); pp=q2a(p); pi=arb.pi(); h=Fr(1,12); N=int((2*pf+14)*12); S=np.zeros(Q+1); sp=[q*(pp*pp+q*q).sqrt() for q in range(Q+2)]; brad=0.
    th=lambda x:(pi*x).tanh(); half=arb(1)/2
    for n in range(1,N+1):
        la=q2a(h*n); l2=la*la; t3=pi*pi/(2*pp*pp*la)*(2*th(la/2)+th(pp-la/2)-th(pp+la/2)); w=(q2a(h)*l2/(2*pi*pi)*t3*pp**6).sqrt()
        a=t3*w; D=arb(0); c=arb(0); e=(1+l2)*half; row=np.empty(Q+1)
        for q in range(Q+1):
            row[q]=float(a); c1=sp[q+1]*(l2+(q+1)*(q+1)).sqrt(); D-=(c1+c-(2*q+1)*(e+q*(q+1)))*a; a+=D/c1; c=c1
        brad=max(brad,float(a.rad())); S+=row*row
    assert brad<1e-17, 'precision in tabB'
    y=.8; Ay=4*PI/(pf*y)*PI**2/4/math.cos(PI*y/2)**2; Ty=4*PI/(pf*pf*y)*PI/2*math.tan(PI*y/2); X=2*pf+10
    eq=pf**6/(2*PI*PI)*Ay**2*(Ty*2*(X**3/3+X)*1.1+1)/math.expm1(2*PI*y*12)                    # quadrature: strip |Im lam|<y
    et=pf**6*(2*pf+14)/(2*pf*pf)*3*math.exp(-14*PI)*(4*PI/pf*4.21)**2                            # lam > 2p+14
    return S*UP, UP*(eq+et+1e-11)
def env(p,q):                                                                                     # p^6 B_k <= env(p,q)*q(q+1)/(k(k+1)) for all k>=q>=1
    return 151.95/(q*(q+1.))*min(p*p*min(t*(q+1)/(2*q+1)+.6456/(t*t*p*p-1) for t in np.arange(1.05/p,2,.002)),p*(1.7*(q+1)/(2*q+1)+.677))
GL={}; YY={}; NI=[]; LG=0        # NI: sizes of the Gauss rules used in this run, LG: largest L of this run (set in main)
def gauss(ni,Lm):                                                                                 # positive half of the 2ni Gauss nodes; 1-x, 1+x, weights, Y_lm (l<=Lm), all from balls
    if ni in GL and YY[ni][0]>=Lm: return GL[ni],YY[ni][1]
    ctx.prec=200+2*Lm; xs=[arb.legendre_p_root(2*ni,k,weight=True) for k in range(ni)]; X=[x for x,w in xs]
    GL[ni]=(np.array([float(1-x) for x in X]),np.array([float(1+x) for x in X]),np.array([float(w) for x,w in xs])); sn=[(1-x*x).sqrt() for x in X]; pm=[(1/(4*arb.pi())).sqrt()]*ni; Y=[]
    for m in range(Lm+1):
        if m: q=(arb(2*m+1)/(2*m)).sqrt(); pm=[v*q*z for v,z in zip(pm,sn)]
        al=[(arb(4*l*l-1)/(l*l-m*m)).sqrt() for l in range(m+1,Lm+1)]; be=[(arb((l-1)**2-m*m)/(4*(l-1)**2-1)).sqrt() for l in range(m+1,Lm+1)]; A=np.zeros((Lm+1-m,ni))
        for k in range(ni):
            a=pm[k]; x=X[k]; A[0,k]=float(a); b=arb(0)
            for i in range(Lm-m): a,b=al[i]*(x*a-be[i]*b),a; A[i+1,k]=float(a)
            assert float(a.rad())<1e-25
        Y.append(A)
    YY[ni]=(Lm,Y); return GL[ni],Y
def steps(p): return Fr(int(2*PI/(4*p+32)*4096),4096)                                              # step of the rule in r
def plan(P):                                                                                       # cut-offs L, Lam and the bound T of the cut at Lam for the nodes r <= R1
    p=float(P); BE,AL,R1=cutpar(p); hrq=steps(p); n1=int(R1/float(hrq)); s=np.array([float(hrq*k/2) for k in range(1,n1+1)])
    LamT=int(p*math.sinh(s[-1])*1.35+60-50/math.log(math.tanh(s[-1]/2))+10*p**.34); fs,rhos=radial(P,LamT,[hrq*k/2 for k in range(1,n1+1)]); lg=np.concatenate([[0],np.cumsum(.5*np.log1p(p*p/np.arange(1,LamT+801.)**2))])
    LL=[]; LA=[]; TT=[]
    for j in range(n1):
        sj=s[j]; k=np.arange(LamT+1,LamT+801.); b=(2*k+1)*np.exp(k*math.log(math.tanh(sj/2))+lg[LamT+1:]); assert b[-1]<.95*b[-2] or b[-1]<1e-300
        T=np.cumsum(((2*np.arange(LamT+1)+1)*np.abs(fs[:,j]))[::-1])[::-1]; T=np.append(T[1:],0)+b.sum()+21*b[-1]+1e-36*LamT**2+(0 if rhos[LamT,j]<1.2e-38 else 0); lam=int(np.argmax(T<1e-19)); assert T[lam]<1e-19,('Lambda',j)
        L=int(BE*p+AL*p*math.sinh(sj)+20); LL.append(L); LA.append(lam); TT.append(T[lam])
    return LL,LA,TT,s
def certify(P):
    t0=time.time(); p=float(P); R1=cutpar(p)[2]; hrq=steps(p); hr=float(hrq); hd=Fr(int(2*PI/(4*p+44)*4096),4096); D=12.; nd=int(D/float(hd)); n1=int(R1/hr); R2=4.3; n2=int(R2/hr); Qr=int(p*math.sinh(R2)+80); Q0=int(p*math.sinh(5.3)+80)
    B,eB=tabB(P,Q0); tB=time.time()-t0; rs=[hrq*n for n in range(1,n2+1)]; fr,rr=radial(P,Qr,rs); r=np.array([float(x) for x in rs]);
    B0=B[:Qr+1]; q=np.arange(Qr+1.); HS2=UP*((2*q+1)*B0@fr**2+max(B[Qr+1:].max(),env(p,Q0+1))*rr[Qr]+eB+1e-12)
    wt=4*PI*hr*p*p*np.sinh(r)*np.sin(p*r); w1=40*PI*hr*p*p*np.sinh(r)*(r*np.cos(p*r)-np.sin(p*r)/p)                # F = sum wt*G,  p^12 df/dp = sum w1*G
    # (E1): |G(x+iy)| <= e^{3p|y|}/cos^6(y/2) (pi^5/2 I2_0(x))^{3/2};  |sin(pz)/p| <= |z| e^{p|y|}, its p-derivative <= |z|^2 e^{p|y|}, |sinh z| <= cosh x
    xx=np.arange(0,60,.01); x1=xx+.01; I20=np.minimum(2*PI**5/15,PI/4*(x1+1)*(x1**4+4*x1**3+12*x1**2+24*x1+24)/np.maximum(np.sinh(xx),1e-9)**2); EQ=EQ1=1e99
    for y in np.arange(1.5,3.1,.05):
        z=np.sqrt(x1*x1+y*y); fac=2*4*PI*math.exp(12*math.log(p)+4*p*y-2*PI*y/hr)*1.001/math.cos(y/2)**6*UP; k=np.cosh(x1)*(PI**5/2*I20)**1.5
        EQ=min(EQ,fac*(np.sum(z*k)*.01+1e-6)); EQ1=min(EQ1,10*fac*(np.sum(z*z*k)*.01+1e-6))
    # (E2)
    n=np.arange(n1,n2); E2=np.sum(abs(wt[n])*HS2[n]**1.5); E21=np.sum(abs(w1[n])*HS2[n]**1.5); r3=hr*np.arange(n2+1,int(14/hr)+1); low=np.arange(0,Q0+1.); c0=env(p,Q0+1)*(Q0+1)*(Q0+2)
    E2near=E2
    for x in r3:
        s2=(p*math.sinh(x))**2; q1=.8*p*math.sinh(x); m=low<=q1; qm=max(q1,Q0+1.)
        h2=np.sum((2*low[m]+1)*B[m]/(s2-low[m]*(low[m]+1)))+(c0*2*math.log((q1+2)/Q0)/(.35*s2) if q1>Q0 else 0)+max(np.max(B[~m],initial=0.),c0/(qm*qm))+eB
        v=4*PI*hr*p*p*math.sinh(x)*(UP*h2)**1.5; E2+=v; E21+=10*v*(x+1/p)
    E2far=E2-E2near; t14=p*p*8e4*15**1.5*math.exp(-28.)*2*max(1,hr*3); E2+=t14; E21+=t14*160
    LL,LA,TT,s=plan(P)
    Lm=max(LL); ds=[hd*k for k in range(1,nd+1)]; d=np.array([float(x) for x in ds]); hdf=float(hd); FL,Rd=radial(P,Lm+1,ds); sh2=np.sinh(d)**2; om=hdf*sh2*4*PI; dsh=d/np.sinh(d)
    X4=UP*(2*PI**4/30+2*np.sum(1/np.maximum(np.sinh(np.arange(0,30,.001))/np.maximum(np.arange(0,30,.001),1e-9),1.)**4)*.001+1e-6)
    ed=min(4*PI*p**3*X4*math.exp(4*p*y-2*PI*y/hdf)*1.001/math.cos(y)**4 for y in np.arange(.8,1.5,.02))
    ls=np.arange(Lm+2.); cl=hdf*(FL**2@d**2); Sc=np.sum(np.sqrt(2*ls+1)*cl); F=F1=E3=E31=E6=E61=0.
    ce=np.arange(1,241)*.05; c0e=ce-.05; kc=np.minimum(np.ceil(ce/hdf).astype(int),nd-1)                       # cells for (E3); rho at the first node beyond the cell
    for j in range(n1):
        L=LL[j]; lam=LA[j]; sj=s[j]; ni=min(v for v in NI if v>=(L+lam)//2+2); (om1,op1,gw),Y=gauss(ni,LG)
        a=np.sinh((d-sj)/2)**2; b=math.sinh(sj)*np.sinh(d)/2; kp=lambda y:(lambda q:np.where(q>1e-12,np.sin(p*q)/np.maximum(p*np.sinh(q),1e-300),1.))(2*np.arcsinh(np.sqrt(y))); W=kp(a[:,None]+np.outer(b,om1))*kp(a[:,None]+np.outer(b,op1))
        L1=L-2*lam; G=h2=0.; a1=a2=0.
        for par in (0,1):
            A=FL[par:L+1:2]; k=len(A); iu=np.triu_indices(k); ia=iu[0].astype(np.int32); ib=iu[1].astype(np.int32); V=((A[ia]*A[ib]*om)@W)*(4*PI*gw*p**3); V=np.ascontiguousarray(V)
            for m in range(L+1):
                i1=(m+1-par)//2
                if i1>=k: break
                y=np.zeros((k,ni)); y[i1:]=Y[m][(par+2*i1-m):L+1-m:2]; j0=int(np.searchsorted(ia,i1)); e=np.empty(len(ia)-j0); K.proj(len(e),ni,V[j0:],ia[j0:],ib[j0:],y,e)
                M=np.zeros((k,k)); M[ia[j0:],ib[j0:]]=e; M[ib[j0:],ia[j0:]]=e; M=M[i1:,i1:]; f=2 if m else 1; M2=M@M; G+=f*np.sum(M2*M); h2+=f*np.sum(M*M); a1=max(a1,np.sum(M2*M2)**.25)
                i2=max(0,(max(L1,-1)+2-par)//2-i1); M=M[i2:,i2:]; a2=max(a2,np.sum((M@M)**2)**.25)
        # matrix error in the Hilbert-Schmidt norm: (E4) rule in d and nodes beyond D; (E5) angle; (E6) rounding; (E7) library
        tI=TT[j]*(2*(PI**2*(1+sj)**2*4)+TT[j]*20); nD=2*4*PI*(L+1)**2/p*math.exp(-2*D)*8*(1+1/hdf*hdf)
        tau=TT[j]*dsh*(2*np.where(d==sj,1.,np.abs(d-sj)/np.maximum(np.sinh(np.abs(d-sj)),1e-300))+TT[j]*dsh); Sabs=p**3*float(np.sum((om@np.abs(W))*gw))*UP      # sum_l (2l+1) f_l^2 <= 1 is used for tau and Sabs
        dA=UP*(ed*(L+1)**1.5+nD+2*p**3*float(np.sum(om*tau))+4*PI*p**3*2*EPSK*Sc+4*(nd+ni+20)*U*Sabs+p**3*1e-16)
        x1=(p**3*(L1+1)*4*PI*tI)**2 if L1>=0 else 0.
        # (E3)
        hn=math.sqrt(h2)*UP; de2=max(0.,HS2[j]-max(0.,hn/UP-dA)**2); sup=np.minimum(1.,1/(p*math.sinh(sj))); q2=np.sinh(c0e)**2-math.sinh(sj)**2; Ws=np.minimum(sup,np.where(q2>0,1/(p*p*np.maximum(q2,1e-12)),1.))
        near=np.cumsum(4*PI*p**3*np.sinh(ce)**2*Ws*np.where(d[kc]>=ce,Rd[L][kc],1.)/(2*L+3))*.05; ok=(1+p*p)*np.sinh(d[kc])**2<=(L+1)*(L+2); ok&=ce>sj+.05
        far=4*PI*p*np.arctan(p/(L+1.))/p/(2*L+3)/np.maximum(1-(math.sinh(sj)/np.sinh(ce))**2,1e-9); ost=float(np.min(np.where(ok,near+far,np.inf))); ost=min(ost,math.sqrt(de2))*UP
        if L1<0: a2=a1
        aa1=a1*UP+dA; aa2=a2*UP+dA; e3=1.5*(aa2+ost)*de2+3*aa1*(2*math.sqrt(x1*de2)+x1); e6=3*(hn+dA)**2*dA+4*(L+60)*U*hn**3
        F+=wt[j]*G; F1+=w1[j]*G; E3+=abs(wt[j])*e3; E31+=abs(w1[j])*e3; E6+=abs(wt[j])*e6; E61+=abs(w1[j])*e6
        if not QUIET and j%max(1,n1//10)==0: print('  r %.3f L %d Lam %d ni %d  HS2 %.5g cut %.3g  |A| %.3g |A22| %.3g o* %.3g  G %.5g err %.2g  dA %.1e  F %.1f E3 %.1f (%.0f s)'%(r[j],L,lam,ni,HS2[j],de2,a1,a2,ost,G,e3,dA,F,E3,time.time()-t0),flush=True)
    E=UP*(EQ+E2+E3+E6)+1e-6*abs(F); E1=UP*(EQ1+E21+E31+E61)+1e-6*abs(F1)
    g=F/p**2; ge=E/p**2; g1=(10*F/p+F1)/p**2; g1e=(10*E/p+E1)/p**2
    print('p=%s F=%.2f +- %.2f  (E1 %.1e, E2 r>%.2f %.1f (r>%.1f: %.1f), E3 cuts %.1f, E4-E7 %.2e)  F/(2pi^2)^4 in [%.4f, %.4f]  L<=%d Q0=%d (tables B %.0f s, all %.0f s)'%(P,F,E,EQ,r[n1-1],E2,R2,E2far,E3,E6,(F-E)/(2*PI*PI)**4,(F+E)/(2*PI*PI)**4,Lm,Q0,tB,time.time()-t0))
    print('VALUE %s %.10e %.10e %.10e %.10e'%(P,g,ge*(1+1e-9),g1,g1e*(1+1e-9)),flush=True); return F-E>0
pl=[plan(P) for P in plist]; LG=max(max(v[0]) for v in pl); top=max(a+b for v in pl for a,b in zip(v[0],v[1]))//2+2; NI=sorted({int(top*x)+1 for x in (.62,.8,1.)})
ok=[certify(P) for P in plist]; print('RESULT equal labels at %d points: F > 0 %s'%(len(ok),'certified at all' if all(ok) else 'NOT certified at some')); sys.exit(0)
