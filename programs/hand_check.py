"""The O5/O7 point with plain Python arithmetic: the twelve equations of Section 5 of the paper, left and right side."""
from points import M57
P,Q,R,b,k,ph,h1,h2,a,c,t5,t7=map(float,M57); B=(t5+t7+ph**2+a**2+c**2)/4
rows=[('4 Lam',4,t5+t7-ph**2-a**2-c**2),('dilaton',0,2*t5+4*t7+2*(h1**2+h2**2)-4*ph**2-2*(a**2+c**2)),('dH=0',b*h1,P*h2),('F3 equation',b*a,-R*c),('H equation',ph*c,b*h2+P*h1),
('F1 Bianchi',t7,ph*Q),('F3 Bianchi',t5,a*R-b*c-h2*ph),('Einstein e1',.5*(R**2-(P-Q)**2),.5*(h1**2+a**2+t5)-B),('Einstein e2',.5*b**2,.5*(h1**2+c**2+t5+t7)-B),('Einstein e3',.5*(P**2-(Q-R)**2),.5*(h2**2+c**2)-B),
('Einstein e4',.5*(Q**2-(P-R)**2),.5*(h1**2+ph**2+c**2+t7)-B),('Einstein e5,e6',b*k-.5*b**2,.5*(h2**2+a**2+t7)-B)]
for n,x,y in rows: print('%-15s %14.8f %14.8f'%(n,x,y))
print('RESULT largest difference %.1e'%max(abs(x-y) for _,x,y in rows))
