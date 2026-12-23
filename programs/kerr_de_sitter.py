"""Program 2 of 4. Kerr-de Sitter black holes: Lemma 1 on the slices t = const, by finite differences with 40 digits, and the
stability operator -Lap - Ric(nu,nu) on both horizons. Independent of program 1 and program 3. Needs numpy and mpmath."""
import sys
import numpy as np
from numpy.polynomial import legendre as Lg
from mpmath import mp, mpf, cos, sin, sqrt, polyroots, nstr
mp.dps=40
failures=0
def report(ok,text):
    global failures
    failures+=not ok; print(('ok      ' if ok else 'FAILED  ')+text)
def horizons(L,a,m):
    """(r_b, r_c), or None if there is no black hole: three positive simple roots are needed for a != 0, two for a = 0"""
    c=[-L/3,0,1-L*a*a/3,-2*m,a*a]
    if a==0: c=c[:-1]
    z=[mp.re(x) for x in polyroots(c,maxsteps=300,extraprec=300) if abs(mp.im(x))<mpf(10)**-20 and mp.re(x)>mpf(10)**-20]
    z.sort(); need=3 if a else 2
    return (z[-2],z[-1]) if len(z)==need else None
def metric(L,a,m):
    """functions of (r, theta): g_rr, g_theta theta, psi = g_phi phi, V, w for ds^2 = -V^2 dt^2 + ... + psi (dphi - w dt)^2"""
    Xi=1+L*a*a/3
    def f(r,th):
        S=r*r+(a*cos(th))**2; s2=sin(th)**2; Dr=(r*r+a*a)*(1-L*r*r/3)-2*m*r; Dt=1+L*(a*cos(th))**2/3; q=r*r+a*a; c=S*Xi**2
        gtt=(-Dr+Dt*s2*a*a)/c; gtp=(Dr*a*s2-Dt*s2*a*q)/c; gpp=(-Dr*(a*s2)**2+Dt*s2*q*q)/c
        return S/Dr,S/Dt,gpp,sqrt(gtp**2/gpp-gtt),-gtp/gpp
    return f
def lemma(L,a,m,r,th,h=mpf(10)**-8):
    """largest defects of S = V Ric - Hess V + (Lap V) g against Lemma 1 in vacuum, of R = 2 Lambda + |K|^2, and of a wrong formula"""
    f=metric(L,a,m); F={(i,j):f(r+i*h,th+j*h) for i in (-1,0,1) for j in (-1,0,1)}
    def jet(k):
        c=F[0,0][k]; p,q,u,v=F[1,0][k],F[-1,0][k],F[0,1][k],F[0,-1][k]
        x=(F[1,1][k]-F[1,-1][k]-F[-1,1][k]+F[-1,-1][k])/(4*h*h)
        return c,[(p-q)/(2*h),(u-v)/(2*h),mpf(0)],[[(p-2*c+q)/h**2,x,mpf(0)],[x,(u-2*c+v)/h**2,mpf(0)],[mpf(0)]*3]
    G=[jet(k) for k in range(3)]; g=[x[0] for x in G]; V,dV,ddV=jet(3); _,dw,_=jet(4); T=range(3)
    dg=lambda i,j,k:G[i][1][k] if i==j else mpf(0)
    ddg=lambda i,j,k,l:G[i][2][k][l] if i==j else mpf(0)
    Gam=[[[(dg(k,i,j)+dg(k,j,i)-dg(i,j,k))/(2*g[k]) for j in T] for i in T] for k in T]
    dGam=lambda k,i,j,l:(ddg(k,i,j,l)+ddg(k,j,i,l)-ddg(i,j,k,l))/(2*g[k])-dg(k,k,l)/g[k]*Gam[k][i][j]
    Ric=[[sum(dGam(k,i,j,k)-dGam(k,i,k,j) for k in T)+sum(Gam[k][k][l]*Gam[l][i][j]-Gam[k][j][l]*Gam[l][i][k] for k in T for l in T) for j in T] for i in T]
    H=[[ddV[i][j]-sum(Gam[k][i][j]*dV[k] for k in T) for j in T] for i in T]; lap=sum(H[i][i]/g[i] for i in T)
    S=lambda i,j:(V*Ric[i][j]-H[i][j]+(lap*g[i] if i==j else 0))/sqrt(g[i]*g[j])
    e=[dw[0]/sqrt(g[0]),dw[1]/sqrt(g[1])]; w2=e[0]**2+e[1]**2; psi=g[2]; c=psi/(2*V)
    good=max(abs(S(0,0)-c*(w2-e[0]**2)),abs(S(1,1)-c*(w2-e[1]**2)),abs(S(0,1)+c*e[0]*e[1]),abs(S(2,2)-2*c*w2),abs(S(0,2)),abs(S(1,2)))
    wrong=max(abs(S(0,0)-c*(w2+e[0]**2)),abs(S(1,1)-c*(w2+e[1]**2)))
    return good,abs(sum(Ric[i][i]/g[i] for i in T)-2*L-psi*w2/(2*V*V)),wrong
def spectrum(L,a,m,rh,side,n=60):
    """three lowest eigenvalues of -Lap - Ric(nu,nu) for angular number 0, 1, 2, and Lambda A/(4 pi). Ric(nu,nu) = (R - 2K)/2 with
    R = 2 Lambda + |K|^2. Metric of the horizon: dx^2 ar^2/E + E dphi^2, x = cos(theta). side = +1 if the slice has r > rh."""
    x,w=Lg.leggauss(n); l,b,r=float(L),float(a),float(rh); Xi=1+l*b*b/3; r2=r*r+b*b; ar=r2/Xi
    E=lambda x:(1+l*(b*x)**2/3)*(1-x*x)*r2**2/((r*r+(b*x)**2)*Xi**2); h=1e-3
    K=-(-E(x+2*h)+16*E(x+h)-30*E(x)+16*E(x-h)-E(x-2*h))/(12*h*h)/(2*ar*ar)
    f=metric(L,a,m); eps=mpf(10)**-10; k2=[]
    for xi in x:
        th=mp.acos(mpf(float(xi))); q=rh+side*eps; M=f(q,th); wr=(f(q+eps/100,th)[4]-f(q-eps/100,th)[4])/(eps/50); k2.append(float(M[2]*wr**2/M[0]/(2*M[3]**2)))
    Ric=l+np.array(k2)/2-K; ev=[]
    for mm in range(3):
        P=[];Q=[]
        for j in range(mm,mm+14):
            c=Lg.Legendre.basis(j).deriv(mm) if mm else Lg.Legendre.basis(j); s=(1-x*x)**(mm/2); p=s*c(x); d=s*c.deriv()(x)-mm*x/(1-x*x)*p
            N=np.sqrt(np.sum(w*p*p)); P.append(p/N); Q.append(d/N)
        P,Q=np.array(P),np.array(Q); A=(Q*w*E(x)/ar)@Q.T+(P*w*ar*(mm*mm/E(x)-Ric))@P.T; Bm=(P*w*ar)@P.T
        ev.append(np.sort(np.linalg.eigvals(np.linalg.solve(Bm,A)).real)[:3])
    return ev,l*ar
index=lambda ev:sum((1 if j==0 else 2)*int(np.sum(e<-1e-7)) for j,e in enumerate(ev))
ev,A=spectrum(mpf(3),mpf(0),mpf(0),mpf(1),-1)
report(max(abs(ev[0]-[-2,0,4]))<1e-6 and abs(A-3)<1e-12,'de Sitter: eigenvalues %s, Lambda A/4pi = %.6f'%(np.round(ev[0],6)+0.,A))
for L,a,m in (('3','0.05','0.12'),('3','0.2','0.2005'),('1','0.3','0.32'),('1','0','0.2')):
    name='Lambda=%s a=%s m=%s: '%(L,a,m); L,a,m=mpf(L),mpf(a),mpf(m); z=horizons(L,a,m)
    if z is None: report(False,name+'not a black hole'); continue
    rb,rc=z; D=[lemma(L,a,m,(2*rc+rb)/3,mpf(t)) for t in ('0.4','1.1','1.5','2.3')]
    report(max(d[0] for d in D)<1e-12 and max(d[1] for d in D)<1e-12,name+'r_b=%s r_c=%s, defects of Lemma 1 %s, of R %s'%(nstr(rb,5),nstr(rc,5),nstr(max(d[0] for d in D),2),nstr(max(d[1] for d in D),2)))
    if a: report(min(d[2] for d in D)>1e-6,name+'control: with the opposite sign of e(w)^2 the defect is at least %s'%nstr(min(d[2] for d in D),2))
    (eb,Ab),(ec,Ac)=spectrum(L,a,m,rb,1),spectrum(L,a,m,rc,-1)
    report(index(eb)==0 and Ab<=1,name+'black hole horizon: index %d, lowest eigenvalue %.4f, Lambda A/4pi = %.4f <= 1'%(index(eb),min(e[0] for e in eb),Ab))
    report(index(ec)==1 and Ac<=3,name+'cosmological horizon: index %d, lowest eigenvalue %.4f, next %.4f, Lambda A/4pi = %.4f <= 3'%(index(ec),ec[0][0],min(ec[0][1],ec[1][0],ec[2][0]),Ac))
for L,a,m in (('3','0.2','0.19'),('1','0.5','0.36')): report(horizons(mpf(L),mpf(a),mpf(m)) is None,'control: Lambda=%s a=%s m=%s is not a black hole and is rejected'%(L,a,m))
print('RESULT ALL CHECKS PASSED' if not failures else 'RESULT %d checks FAILED'%failures); sys.exit(failures>0)
