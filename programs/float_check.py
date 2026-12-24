# NUMERICAL second program (floating point), formulas not shared with certify_window.py: no addition theorem, no 3j or 6j symbols, no balls.
# G(r) = trace of M(r)^3, M from W(x) = K_a(x_1,x) K_b(x_2,x) on a (distance, angle) grid around a centre that may be moved between x_1 (0) and x_2 (1);
# the result must not depend on the centre.  T(p12) = (2 pi^2)^-4 4 pi/p12 int sinh r sin(p12 r) G(r) dr.   usage: float_check.py L
import sys,time,numpy as np
t0=time.time(); L0=int(sys.argv[1]); PI=np.pi
def radial(c,L,d):          # f_l^c: upward recurrence where stable, Miller's downward recurrence elsewhere
    co=1/np.tanh(d); sh=np.sinh(d); f0=np.sin(c*d)/(c*sh); f1=(co*f0-np.cos(c*d)/sh)/np.sqrt(c*c+1); out=np.zeros((L+1,len(d))); out[0]=f0; out[1]=f1; up=sh>max(L/6.,1.)
    for l in range(1,L): out[l+1]=((2*l+1)*co*out[l]-np.sqrt(c*c+l*l)*out[l-1])/np.sqrt(c*c+(l+1)**2)
    lo=~up; z=co[lo]; y1=np.zeros(lo.sum()); y=np.full(lo.sum(),1e-250); dn=np.zeros((L+1,lo.sum()))
    for l in range(L+80+int(3*c),0,-1):
        y1,y=y,((2*l+1)*z*y-np.sqrt(c*c+(l+1)**2)*y1)/np.sqrt(c*c+l*l)
        if l-1<=L: dn[l-1]=y
        s=np.where(np.abs(y)>1e100,1e-100,1.0); y=y*s; y1=y1*s; dn*=s
    a,b=f0[lo],f1[lo]; u=np.abs(a)>np.abs(b); out[:,lo]=dn*np.where(u,a/np.where(u,dn[0],1),b/np.where(u,1,dn[1])); return out
def ylm(L,x):
    res=[]; s=np.sqrt(1-x*x); pmm=np.full_like(x,np.sqrt(1/(4*PI)))
    for m in range(L+1):
        if m: pmm=pmm*s*np.sqrt((2*m+1)/(2*m))
        P=[pmm]
        if m<L: P.append(np.sqrt(2*m+3)*x*pmm)
        for l in range(m+2,L+1): P.append(np.sqrt((4*l*l-1)/(l*l-m*m))*(x*P[-1]-np.sqrt(((l-1)**2-m*m)/(4*(l-1)**2-1))*P[-2]))
        res.append(np.array(P))
    return res
def Kp(p,ch): r=np.arccosh(np.maximum(ch,1+1e-14)); return np.sin(p*r)/(p*np.sinh(r))
def Gs(rs,a,b,c,centre,L,ns,h,dmax=9.):
    d=h*np.arange(1,int((dmax+max(rs)*max(centre,1-centre))/h))[:,None]; x,w=np.polynomial.legendre.leggauss(ns); Y=ylm(L,x); g=radial(c,L,d[:,0]); out=[]
    for r in rs:
        al=centre*r; be=r-al; W=np.sinh(d)**2*Kp(a,np.cosh(al)*np.cosh(d)-np.sinh(al)*np.sinh(d)*x)*Kp(b,np.cosh(be)*np.cosh(d)+np.sinh(be)*np.sinh(d)*x)*w*h; t=0
        for m in range(L+1):
            y=Y[m]; n=len(y); A=(W@(y[:,None]*y[None]).reshape(n*n,-1).T).T.reshape(n,n,-1); M=8*PI**2*(A*g[m:][:,None]*g[m:][None]).sum(2); v=np.trace(M@M@M)*(2 if m else 1); t+=v
            if m>3 and abs(v)<1e-9*abs(t): break
        out.append(t)
    return np.array(out)
def T(p,rs,G): return (2*PI**2)**-4*4*PI/p*(np.sinh(rs)*np.sin(p*rs)*G).sum()*(rs[1]-rs[0])
print('control, all labels 1 and 2 (published 9.526e-3 and 9.095e-6):')
rs=np.arange(0,6.01,.2)
for q in (1.,2.): print('  labels %g: T = %.4e'%(q,T(q,rs,Gs(rs,q,q,q,.5,min(L0,12),48,.08))),'%.1f s'%(time.time()-t0),flush=True)
print('single symbols with all five tetrahedron inequalities strict, labels (p12; a,a,a; b,b,b; c,c,c), for two centres:'); ok=True
for p,a,b,c in ((4.5,6.8,2.,2.5),(4.5,7.3,2.5,2.5)):
    rs=np.arange(0,5.01,.1); v=[T(p,rs,Gs(rs,a,b,c,s,L0,64,.05)) for s in (0.,.4)]; ok&=max(v)<0; print('  (%g; %g; %g; %g): %.4e  %.4e'%(p,a,b,c,*v),'%.1f s'%(time.time()-t0),flush=True)
print('windows of certify_window.py: b^2 S (same units) and single symbols')
for b,de,c,p0,s in ((20.,3.8,2.,34.,4.5),(20.,4.8,2.5,30.,5.),(30.,3.8,2.,50.,7.),(20.,2.,2.,34.,4.5)):
    a=b+de; rs=np.arange(0,32./b,.6/b); G=Gs(rs,a,b,c,.5,L0,64,.6/b); S=(np.sinh(rs)*np.exp(-(s*rs)**2/2)*np.sin(p0*rs)*G).sum()*rs[1]*(a*b)**3/(4*PI)**3*b*b
    print('  a=%g b=%g c=%g p0=%g s=%g: b^2 S = %.5e, T(p12=%g) = %.4e'%(a,b,c,p0,s,S,p0,T(p0,rs,G)),'%.1f s'%(time.time()-t0),flush=True)
print('RESULT floating point check:','both single symbols negative at both centres' if ok else 'NOT negative')
