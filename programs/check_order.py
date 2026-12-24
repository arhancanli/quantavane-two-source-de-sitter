#!/usr/bin/env python3
"""Program 5. Exact rational arithmetic for Sections 8 and 10 of the paper (charged holes, Lambda > 0). No floating point decides anything.
Part 1: the formula for C with P = N T f/zeta (Lemma 7) from its definition, at random rational points, every n.
Part 2: the polynomial inequalities of the D = 6 theorem, by Bernstein coefficients on boxes in (A, v).
Part 3: algebra of the order at fixed A and of the closed-form bound. Part 4: D = 7, l = 3. Part 5: the reductions of Section 10 at random points. Each part has a control that must fail."""
from fractions import Fraction as Fr
import random, sys, time
from math import comb
random.seed(47); t00=time.process_time()
def rnd(a,b,d=60): return Fr(a)+(Fr(b)-Fr(a))*Fr(random.randint(1,d-1),d)
def data(n,l,A,lam):
    N=n-1; m=Fr((l-1)*(l+n)); k2=Fr(l*(l+N)); be=4*m/((n+1)*A)
    q=(A/(n+1)-1+lam)/(1+be); x=1-lam+q
    assert A*A-(n+1)*x*A==4*m*q
    return N,m,k2,be,q,x
def C_def(n,l,A,lam,r,y0,tau,nu2,p=None):
    """C = U + rP' - NP + 2NwP - P^2/f, with P = f G; derivatives by hand rules from r only"""
    N,m,k2,be,q,x=data(n,l,A,lam); s=Fr(1)/r**N; H=m+n*A*s/2; w=(n*A*s/2)/H; U=k2*(1-Fr(2*N,n)*w)
    f=1-lam*r*r-x*s+q*s*s; rf=-2*lam*r*r+N*x*s-2*N*q*s*s; y=r**N-1; z=y+y0
    ry=N*(1+y)                                       # r dy/dr
    if p is None: T=Fr(1,2)+tau; rT=(nu2+tau*tau)*ry/z   # tau = nu tan(psi), psi = nu log z + const
    else: T=p; rT=Fr(0)
    G=N*(1+y)*T/z; rG=N*(ry*T/z+(1+y)*rT/z-(1+y)*T*ry/z**2)
    P=f*G; rP=rf*G+f*rG
    return U+rP-N*P+2*N*w*P-P*G, (N,s,w,U,f,rf,y)
def part1(bad=False):
    c=0
    for n in range(2,14):
        for _ in range(6):
            l=random.randint(2,6); A=rnd(2,4*n); lam=rnd(0,1); r=rnd(1,3); y0=rnd(0,2); tau=rnd(-1,2); nu2=rnd(0,1); p=rnd(0,2)
            C,(N,s,w,U,f,rf,y)=C_def(n,l,A,lam,r,y0,tau,nu2); ze=(1-s)+y0*s; T=Fr(1,2)+tau
            R=U+N*T/ze*(rf+2*N*w*f)-N*N*(Fr(3,4)-nu2+(1 if bad else 2)*tau)*f/ze**2
            if C!=R: return False
            C,_=C_def(n,l,A,lam,r,y0,tau,nu2,p)
            if C!=U+N*p/ze*(rf+2*N*w*f)-N*N*p*(1+p)*f/ze**2: return False
            c+=2
    return c
# ---- polynomials in (A, v): dict (i,j)->Fraction
def add(*ps):
    o={}
    for p in ps:
        for k,c in p.items(): o[k]=o.get(k,0)+c
    return o
def mul(*ps):
    o={(0,0):Fr(1)}
    for p in ps:
        t={}
        for (i,j),c in o.items():
            for (a,b),d in p.items(): t[i+a,j+b]=t.get((i+a,j+b),0)+c*d
        o=t
    return o
def K(c): return {(0,0):Fr(c)}
def sc(c,p): return {k:Fr(c)*x for k,x in p.items()}
Av={(1,0):Fr(1)}; V={(0,1):Fr(1)}; S1=add(K(1),sc(-1,V))
def bern(p,a0,a1,v0,v1):
    """minimal and maximal Bernstein coefficient on the box"""
    da=max(i for i,j in p); dv=max(j for i,j in p); a0,a1,v0,v1=map(Fr,(a0,a1,v0,v1))
    M=[[Fr(0)]*(dv+1) for _ in range(da+1)]
    for (i,j),c in p.items():                          # shift to [0,1]^2
        for a in range(i+1):
            ca=comb(i,a)*(a1-a0)**a*a0**(i-a)
            if ca==0: continue
            for b in range(j+1):
                cb=comb(j,b)*(v1-v0)**b*v0**(j-b)
                if cb: M[a][b]+=c*ca*cb
    B=[[sum(M[a][j]*Fr(comb(i,a),comb(da,a)) for a in range(i+1)) for j in range(dv+1)] for i in range(da+1)]
    B=[[sum(B[i][b]*Fr(comb(j,b),comb(dv,b)) for b in range(j+1)) for j in range(dv+1)] for i in range(da+1)]
    return min(map(min,B)),max(map(max,B))
def low(p,v0,v1,na=2,nv=4,a0=Fr(76,10),a1=Fr(973,100)):
    v0,v1=Fr(v0),Fr(v1)
    return min(bern(p,a0+(a1-a0)*i/na,a0+(a1-a0)*(i+1)/na,v0+(v1-v0)*j/nv,v0+(v1-v0)*(j+1)/nv)[0] for i in range(na) for j in range(nv))
b3=Fr(40,81); b4=b3*Fr(11,12); b5=b4*Fr(14,15)
# common factors: Dn = A+3, W = A^2-4A-6 (both > 0). 1-q=(12-A)(A+2)/(8 Dn), om=W/(6 Dn), nu^2=Nn/(12 W)
Dn=add(Av,K(3)); W=add(mul(Av,Av),sc(-4,Av),K(-6)); Nn=add(sc(-3,mul(Av,Av)),sc(52,Av),K(-222)); Q1=mul(add(K(12),sc(-1,Av)),add(Av,K(2)))
As=mul(Av,S1); L3=add(K(3),As)                         # 3 + A s
def part2(tau=Fr(1,5),show=True):
    res={}
    # J0*Dn*W, J1*Dn*W : (3+As) C_1/v at tau = 0 and tau
    c1=add(mul(Av,Av,Av),sc(-12,mul(Av,Av)),sc(66,Av),K(-72)); c2=mul(Av,add(K(12),sc(-1,Av)),add(Av,K(2)))
    base=add(sc(Fr(1,8),mul(c1,W)),sc(Fr(1,2),mul(c2,V,W)),sc(Fr(-1,8),mul(Nn,Av,W)))     # c0 = -Nn/8
    G0W=add(mul(add(K(15),sc(12,S1),sc(-7,As),sc(16,mul(As,S1))),W),sc(-1,mul(Nn,L3)))     # G0*W
    co0=sc(Fr(9,160),mul(Q1,G0W))                                                      # coefficient of rho3 = R/v
    extra=add(sc(Fr(5,6),L3),K(-6))
    co1=add(co0,sc(-tau*Fr(27,40),mul(Q1,V,extra,W)))
    rho=add(K(b3),sc(b4,V),sc(b5,mul(V,V)))
    J0=add(base,mul(co0,rho)); J1=add(base,mul(co1,rho),sc(-9*tau,mul(W,W)),sc(-tau*Fr(27,40)*b3,mul(Q1,L3,W)))
    res['coefficient of R/v, tau=0']=low(co0,0,1); res['coefficient of R/v, tau=1/5']=low(co1,0,1)
    DW=mul(Dn,W); eps=Fr(1,20)
    res['J0 - 1/2']=low(add(J0,sc(Fr(-1,2),DW)),0,1); res['J1 - 1/20']=low(add(J1,sc(-eps,DW)),0,1,4,8)
    # S for v <= 2/5.  1+be=(5A+24)/(5A); all multiplied by positive factors
    P5=add(sc(5,Av),K(24)); be2=add(K(24),sc(10,Av))                                   # (be+2)(5A)=24+10A
    kh=add(sc(2,P5),sc(3,be2))                                                        # kappa^ * P5
    rm=add(K(Fr(2,3)),sc(Fr(5,9),V))
    g1lo=add(mul(add(rm,sc(b3,mul(V,V))),P5),be2,sc(-5,mul(Av,V)))                     # g1*P5, lower
    g1up=add(g1lo,sc(2*b4,mul(V,V,V,P5)))
    tail=add(K(Fr(1,3)),sc(Fr(10,27),V),sc(Fr(3,4)*b3,mul(V,V)),sc(2*b4,mul(V,V,V)))
    Bk=add(sc(6,mul(As,g1lo)),sc(-3,mul(add(K(24),sc(15,Av),sc(-10,mul(Av,V))),L3)),sc(-1,mul(tail,P5,L3)))   # Bk*P5*L3
    res['B (S at tau_min)']=low(Bk,0,Fr(2,5))
    # F2 = om - a R, a = 3(1-q)/5, R <= v(b3+b4 v+2 b5 v^2) for v <= 1/2 (used for v <= 2/5); F2*(120 Dn) = 20 W - 9 Q1 R
    Rup=mul(V,add(K(b3),sc(b4,V),sc(2*b5,mul(V,V)))); F2=add(sc(20,W),sc(-9,mul(Q1,Rup)))
    res['F2 on v<=2/5']=low(F2,0,Fr(2,5))
    # S(tau)=(1/2+tau) S1 + (1/4+tau-nu^2)(18 F2 - 9 om g2); S1>= v[54 F2/L3 + 9 om Bk/(s kh)], g2 = 3 g1/(s kh)
    # multiply by 120 Dn * L3 * s*kh * 12 W ; om = 20W/(120 Dn)
    A1=mul(V,add(sc(54,mul(F2,S1,kh)),sc(180,mul(W,Bk))))                               # S1 * (120 Dn L3 s kh); Bk includes P5*L3
    A2=add(sc(18,mul(F2,S1,kh,L3)),sc(-540,mul(W,g1up,L3)))
    Sx=add(sc((Fr(1,2)+tau)*12,mul(A1,W)),mul(add(sc(12*(Fr(1,4)+tau),W),sc(-1,Nn)),A2))
    res['S at tau=1/5']=low(Sx,0,Fr(2,5),4,8)
    # window data
    res['W']=low(W,0,1); res['nu^2 < 0.0085']=low(add(sc(12*Fr(85,10000),W),sc(-1,Nn)),0,1,40,1)
    return res
def part3():
    ok=True
    for n in range(3,14):
        for _ in range(5):
            l=random.randint(2,6); A=rnd(2,3*n); a=rnd(0,Fr(1,3)); b=rnd(Fr(1,3),1); r=rnd(1,3)
            N,m,k2,be,q,x=data(n,l,A,a); _,_,_,_,q2,x2=data(n,l,A,b); s=1/r**N
            d=(1-b*r*r-x2*s+q2*s*s)-(1-a*r*r-x*s+q*s*s); g=r*r-(be*s+s*s)/(1+be)
            ok&= d==-(b-a)*g and g>0
            # integral of U/(r^2h^2): antiderivative in s, derivative checked through a rational identity
            B=n*A/(2*m); yy=B*s; w=yy/(1+yy); U=k2*(1-Fr(2*N,n)*w)
            # d/ds [ s(... ) ]: G(s)=((n-2)Bs-1)/(1+Bs)^2, G' = B[n-(n-2)Bs]/(1+Bs)^3 ; U/(1+Bs)^2 = k2/(n B) G'
            Gp=B*((n-2)*(1+yy)-2*((n-2)*yy-1))/(1+yy)**3
            ok&= U/(1+yy)**2==k2/(n*B)*Gp
            y2=B*rnd(0,1); lhs=((n-2)*yy-1)*(1+y2)**2-((n-2)*y2-1)*(1+yy)**2
            ok&= lhs==(yy-y2)*(n+yy+y2-(n-2)*yy*y2)
    return ok
def part4(p=Fr(1,2),l3=True):
    """D = 7 (n=5, N=4), l = 3, extremal member, 32/3 <= A <= 16: C >= 0 with P = 4 p f/(1-s).
    C is linear in X = a R; lower and upper values of X: series for v <= 7/10, 0 <= X <= om for v >= 7/10 (f >= 0)."""
    b3=Fr(5,16); b4=b3*Fr(7,8); b5=b4*Fr(9,10); a0,a1=Fr(32,3),Fr(16)
    Dq=add(sc(10,Av),K(64)); L=add(K(32),sc(5,As)); om4=add(sc(5,mul(Av,Av)),sc(-20,Av),K(-64))    # om*4*Dq
    aD=sc(Fr(2,3),mul(add(K(16),sc(-1,Av)),add(Av,K(4))))                                          # a*Dq
    Ux=sc(21,mul(add(K(32),sc(-3,As)),Dq)); AsV=mul(As,V)
    fix=add(Ux,sc(4*p,mul(om4,add(mul(add(sc(2,S1),K(-1-p)),L),sc(10,AsV)))),sc(-16*p*b3,mul(aD,V,L)))
    co=add(mul(add(K(1+p),sc(-2,S1),sc(Fr(-3,4),V)),L),sc(-10,AsV))                                # factor of 16 p X Dq
    X=lambda t: mul(aD,V,add(K(b3),sc(b4,V),sc(t*b5,mul(V,V))))
    at=lambda t: add(fix,sc(16*p,mul(X(t),co)))
    top=add(fix,sc(4*p,mul(om4,co)))                                                               # X = om
    s=Fr(7,10)
    return {'l=3 lower X, v<=.7':low(at(1),0,s,2,4,a0,a1),'l=3 upper X, v<=.7':low(at(Fr(10,3)),0,s,2,4,a0,a1),
            'l=3 lower X, v>=.7':low(at(1),s,1,2,3,a0,a1),'l=3 X=om, v>=.7':low(top,s,1,2,3,a0,a1)}
def part5(K1=60,tau_top=Fr(1,5)):
    """D = 6: the hand reductions against the original formula, exactly, at random rational points (guards against slips of the pen)"""
    ev=lambda p,A,v: sum(c*A**i*v**j for (i,j),c in p.items()); ok=True; Y=Fr(5,10**10); used=[0,0]
    def C(A,s,r,lam,y0,tau,nu2):
        N,m,k2,be,q,x=data(4,2,A,lam); w=(2*A*s)/(6+2*A*s); f=1-lam*r*r-x*s+q*s*s; rf=-2*lam*r*r+3*x*s-6*q*s*s; ze=1-s+y0*s
        return f,k2*(1-Fr(3,2)*w)+3*(Fr(1,2)+tau)/ze*(rf+6*w*f)-9*(Fr(3,4)-nu2+2*tau)*f/ze**2
    for i in range(K1):
        A=rnd(Fr(7613,1000),Fr(972,100)); qe=A*(A-2)/(8*(A+3)); le=Fr(3,5)*(1-qe); W=A*A-4*A-6; nu2=(52*A-222-3*A*A)/(12*W); om=(4*qe-1)/3
        r=rnd(1,Fr(23,10)) if i%2 else 1+Fr(random.randint(1,99),10**random.randint(3,12)); s=1/r**3; v=1-s; R=(r*r-1-Fr(2,3)*v-Fr(5,9)*v*v)/v**2; rho=R/v
        G0=15+12*s-7*A*s+16*A*s*s-12*nu2*(3+A*s); c0=(3*A*A-52*A+222)/8
        J0=(A**3-12*A*A+66*A-72)/(8*(A+3))+A*(12-A)*(A+2)/(2*(A+3))*v+c0*A/(3+A)+Fr(9,20)*(1-qe)*G0*rho
        J1=J0-Fr(54,5)*om-Fr(27,25)*(1-qe)*((3+A*s)*b3+(Fr(5,6)*(3+A*s)-6)*R)
        f,c=C(A,s,r,le,Fr(0),Fr(0),nu2); ok&= (3+A*s)*c==v*J0
        f,c=C(A,s,r,le,Fr(0),Fr(1,5),nu2); ok&= (3+A*s)*c>=v*J1
        ok&= b3+b4*v+b5*v*v<=rho and (v>Fr(1,2) or rho<=b3+b4*v+2*b5*v*v)
        be=24/(5*A); kh=2+3*(be+2)/(1+be); lam=le-3*om*Y/kh                          # the hole with r_h f'(r_h) = 3 om Y
        for tau in ((-(Fr(1,4)-nu2),Fr(0),tau_top) if v<=Fr(2,5) else (Fr(0),tau_top)):
            f,c=C(A,s,r,lam,Y,tau,nu2)
            if f>=0: ok&= c>=0; used[v>Fr(2,5)]+=1
        ok&= 3*om*Y<=Fr(1,10**9)
    return ok and min(used)>5, used
if __name__=='__main__':
    p=part1(); print('part 1: C formula exact at',p,'random points; control (wrong factor) rejected:',part1(True) is False)
    r=part2(); good=True
    for k,x in r.items(): print(f'part 2: {k:32s} smallest Bernstein coefficient {float(x):.5g}', 'ok' if x>0 else 'NOT POSITIVE'); good&=x>0
    rc=part2(Fr(3,10)); print('part 2 control tau = 3/10 rejected:',min(rc['J1 - 1/20'],rc['S at tau=1/5'])<=0)
    # s_c >= 0.07: F2(0.93) < 0 for q <= 0.7383 (A <= 9.73): (4q-1)/3 < (3/5)(1-q) R, R=(r2-1-2v/3-5v^2/9)/v^2, r2=0.07^(-2/3) >= 5.88
    v=Fr(93,100); r2=Fr(588,100); c=(r2)**3*Fr(7,100)**2<1; q=Fr(973,100)*Fr(773,100)/(8*Fr(1273,100)); R=(r2-1-2*v/3-5*v*v/9)/v**2
    sc_ok=c and (4*q-1)/3<Fr(3,5)*(1-q)*R; print('part 2: cosmological horizon at s >= 0.07:',sc_ok)
    p3=part3(); print('part 3: monotonicity and closed criterion:',p3)
    r4=part4(); g4=True
    for k,x in r4.items(): print(f'part 4: {k:32s} smallest Bernstein coefficient {float(x):.5g}','ok' if x>0 else 'NOT POSITIVE'); g4&=x>0
    print('part 4 control p = 6/5 rejected:',min(part4(Fr(6,5)).values())<=0)
    p5,us=part5(); print('part 5: D = 6 reductions and C >= 0 at y0 = 5e-10, exact at random points:',p5,us,'; control tau = 1/2 rejected:',part5(60,Fr(1,2))[0] is False)
    ok=bool(p) and good and sc_ok and p3 and g4 and p5
    print('RESULT ALL CHECKS PASSED' if ok else 'RESULT NOT PASSED'); sys.exit(0 if ok else 1)
