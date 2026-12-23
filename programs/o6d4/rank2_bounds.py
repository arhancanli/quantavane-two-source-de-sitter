"""Lemmas 28 to 30: every constant of the hand estimates recomputed (floating point; the bounds have room, see the printed table).  F0=1, L >= e/18, L < 1/6, y < 2/3."""
from math import sqrt,exp
s0=sqrt(7); sB=sqrt(5/3); CASES=((150,.01),(100,.05),(60,.2))
def box(P):
    """k, g > 0: bounds of n2, n3, |R|, |S| for p < P"""
    b,c=6.34+2.06*P*P,6+2.821*P*P; return sqrt(b),sqrt(c),sqrt(5*(P*P+b+c))+1
def mixed(P): return P+2.52,2.45,sqrt(5*(P*P+(P+2.52)**2+6.36))+1            # one of k, g negative: the larger and the smaller of n2, n3, and |R|, |S|
def positive(P,e):
    """k, g > 0, p >= P.  A = k n2, B = g n3.  Returns the table line for A >= B and the one for B > A."""
    L=e/18; dl=(2/3)/P; w=s0+dl
    A=(P-s0)/2
    for _ in range(2): q=w/A; B=((P/A)*w/(1-q)+dl/(1-q))/(2-1/(1-q)); A=max(A,P-s0-B)
    m2=1-w/A; K=m2*A/P; m3=1/(2-B/(P+A)); c=6.67/(1+K-(1+1/m2)*m3**2); one=(B,1-m2,K,m3,c,(c+1+1/K)/sqrt(12*L))
    B=(P-s0)/2
    for _ in range(3): q=w/B; A=((P/B)*w/(1-q)+dl)/(2-1/(1-q)); B=max(B,P-s0-A)
    m3=1-w/B; G=m3*B/P; m2=1/(2-(A+2*dl)/(P+B)); b=6.67/(1+G-(1+(1+dl/P)/m3)*m2**2); g=sqrt(G); r7=min(sqrt(8-16*l/P**2)-4*sqrt(l)*(1+dl/P)/g/P for l in (1e-9,1/6)); two=(A,1-m3,G,m2,b,(2.34+1.093*b)/(min(G,1)*sqrt(7.8*L))); return one,two,r7>=sqrt(7.8)
def main():
    ok=True; X=[i/1e4 for i in range(10001)]; a=(1/(2-sB),1/(sB*(2-sB)),max(2*(x+x*(1-x)/(2-sB)) for x in X),max(2*(1.4105*x+1.4105*x*(1-1.4105*x*(2-sB))) for x in X))
    print('Lemma 28: Y < %.4f, G < %.4f, 2 max(X+XY) = %.4f, 2 max(Y+XY) = %.4f'%a); ok&=a[0]<1.4105 and a[1]<1.093 and a[2]<2.06 and a[3]<2.821
    for P,B in ((60,(89,104,327)),(100,(171,171,544)),(150,(255,255,815))): q=box(P); z=mixed(P); print('p < %d: k,g>0: n2 < %.1f, n3 < %.1f, |R|,|S| < %.2f;  mixed signs: %.1f, %.2f, %.1f'%((P,)+q+z)); ok&=all(s<t for s,t in zip(q,B)) and z[0]<63*P/60 and z[2]<196*P/60
    q=1-.01-sqrt(2.1*.05/3); print('e <= 0.01: xi1 > %.4f, p < %.3f'%(q,sqrt(5)/q)); ok&=sqrt(5)/q<2.8
    print('Lemma 29, k,g>0       A >= B: B <  1-m2 <    K >    m3 <    c <    p <  |  B > A: A <  1-m3 <    G >    m2 <    b <    p <')
    for P,e in CASES: o,t,r=positive(P,e); ok&=r and o[-1]<P and t[-1]<P; print('  p >= %3d, e >= %.2f          %5.2f  %.4f  %.4f  %.4f  %5.2f  %6.1f  |        %5.2f  %.4f  %.4f  %.4f  %5.2f  %6.1f'%((P,e)+o+t))
    for P,e in ((100,.01),(100,.05),(60,.2)):
        K=1-sqrt(25.4)/P; q=(8.67/(K*sqrt(12*e/18)),8.36/(K*sqrt(8*e/18))); lim=150 if e==.01 else P; ok&=max(q)<lim; print('  mixed signs, p >= %d, e >= %.2f: K or G > %.3f, p < %.1f (k>0>g), p < %.1f (k<0<g)'%(P,e,K,*q))
    # Lemma 30
    s=(3.078+sqrt(3.078**2+8))/2; r=(2.583*sqrt(2)+sqrt(2*2.583**2+8))/2; br=7.84+6.34+2.06*7.84+6+2.821*7.84; q=sqrt(5*br)+1; e1=1/(9*1.92*(s*s)**2*(br+.667+q*q)); D=r*r
    f2=(11.001+.667+(sqrt(55.005)+.667)**2)/2+sqrt(5.001*6); e2=(1/(9*D)/(sqrt(D)*f2))**2; lo=sqrt(1/(9*D)*1/(18*D)); cm=1/(18*D); f=sqrt(D)
    rough=(5.001*5/3+25.02)/2+2.5005; c1=.5774*(10/3*sqrt(5.001)+5.001*1.00001)+1.1551; e3=((lo/c1)**2,(sqrt(cm)/(f*rough))**2,(sqrt(.25*cm)/(f*((5*5/3+4.001)/2+sqrt(6))))**2,(lo/(f*((2*5/3+1.001)/2+sqrt(.75))))**2)
    print('Lemma 30: k,g>0: D < %.2f e, bracket %.0f, e > %.2g;  k>0>g: D < %.2f e, factor %.1f, e > %.3g;  k<0<g: four cases e > %.3g, %.3g, %.3g, %.3g'%(s*s,br+.667+q*q,e1,D,f*f2,e2,*e3)); ok&=e1>5e-7 and e2>1.2e-9 and min(e3)>1e-7
    print('RESULT all constants of Lemmas 28 to 30 hold: %s'%ok)
if __name__=='__main__': main()
