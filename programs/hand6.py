"""The O6/D6 solution with plain arithmetic: the nine equations of Section 3 of the paper, both sides, with the printed twelve-decimal numbers.
O6-planes along e1 e2 e3 (charge t > 0), D6-branes along e3 e4 e5 (charge -T < 0), r = -1/2, Lam = 1.  Standard library only."""
r=-0.5; s=0.030074021755; A=7.337093610798; C=3.006427081480; F0=6.750789511017; p1=3.073823905144; p3=3.048757138648
h=-4.838245791621; k=-4.020099753372; m=0.040832920925
t=2*A*p1+C*p3-F0*h; T=2*r*A*p1-r*C*p3-F0*k
EQ=[('4 Lam = ...','t-T',t-T,4+F0**2+2*p1**2+p3**2),
 ('dilaton','h^2+k^2+2m^2',h**2+k**2+2*m**2,F0**2-6),
 ('Einstein e3','C^2(1+r^2)',C**2*(1+r**2),2+2*m**2+p3**2),
 ('Einstein e6','A^2(1+r)^2',A**2*(1+r)**2,s**2*C**2+4+m**2+p1**2),
 ('Einstein e1+e4','s^2C^2+2sAC(1-r)+m^2',s**2*C**2+2*s*A*C*(1-r)+m**2,2.0),
 ('Einstein e1-e4','4sAC(1+r)+(2A^2+C^2)(1-r^2)',4*s*A*C*(1+r)+(2*A**2+C**2)*(1-r**2),k**2-h**2+t+T),
 ('H equation e14','A(h+rk)',A*(h+r*k),-F0*p1),
 ('H equation e36','C(h-rk)+2sCm',C*(h-r*k)+2*s*C*m,-F0*p3),
 ('dF2 on 234','mF0',m*F0,s*C*p3)]
# the Einstein equation (3) of the paper along e1, e4, e3, e6: Ricci tensor of the algebra on the left, fluxes and sources on the right
H2=h**2+k**2+2*m**2; f22=2*p1**2+p3**2; B=(t-T+F0**2+f22)/4
EIN=[('Ricci e1 = e2',A**2*(1-r**2)/2-C**2*(r**2+s**2)/2+2*r*s*A*C,(k**2+m**2+p1**2+t)/2-B),('Ricci e4 = e5',-A**2*(1-r**2)/2-C**2*(1+s**2)/2-2*s*A*C,(h**2+m**2+p1**2-T)/2-B),
 ('Ricci e3',C**2*(1+r**2)/2,(2*m**2+p3**2+t-T)/2-B),('Ricci e6',s**2*C**2-A**2*(1+r)**2,(h**2+k**2+p3**2)/2-B)]
if __name__=='__main__':
    for n,l,a,b in EQ: print('%-16s %-30s %18.12f %18.12f'%(n,l,a,b))
    for n,a,b in EIN: print('%-16s %-30s %18.12f %18.12f'%(n,'',a,b))
    R6=2*EIN[0][1]+2*EIN[1][1]+EIN[2][1]+EIN[3][1]
    print('t = %.12f  T = %.12f  |H|^2 = %.6f  |F2|^2 = %.6f  R6 = %.6f  g_s T10 = 7t = %.4f and -7T = %.4f'%(t,T,H2,f22,R6,7*t,-7*T))
    d=max([abs(a-b) for _,_,a,b in EQ]+[abs(a-b) for _,a,b in EIN]); print('RESULT equations 9 unknowns 10, the same with the Ricci tensor, largest difference %.1e below 1e-9: %s'%(d,d<1e-9))
