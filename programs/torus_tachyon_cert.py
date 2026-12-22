"""Instability of the solutions with O4/D6, O5/D5 and O5/D7, in ball arithmetic.
V(d,y) = potential when the frame is scaled, e^a -> exp(y_a) e^a, with the four-dimensional dilaton d; M_p=1, V=Lam=1 at the solution.
Kinetic energy (2 d'^2 + sum y_a'^2)/2.  Each component of f, H, F_q and each source gives one exponential, so the derivatives along a fixed
direction u are finite sums.  The 24 numbers are read from torus_point60.txt and get the error 1e-20 (the certified radius is 2^-80 < 1e-24)."""
import sys
from flint import arb,fmpq,ctx
ctx.prec=200; P={}
for l in open('torus_point60.txt'):
    a,b=l.split('='); P[a.strip()]=arb(b.strip())+arb(0,1)*arb(10)**-20
al,nu,c,k,q,w,t4,T=(P[a] for a in('al','nu','c','k','q','w','t4','T'))
f={('4','15'):al,('1','45'):nu,('2','45'):c}                      # f^a_bc, b<c up to sign
H={a:P['H'+a] for a in('125','135','156','235','256')}; H.update({'136':-c*k,'236':nu*k})
F={a:P['F'+a] for a in('15','25','35','16','26','36','1245','1246','1234','1346','2346')}; F.update({'13':-c*q,'23':nu*q,'1345':nu*w,'2345':c*w})
src=[('4',t4),('123',-T)]
def dual(z):                                                       # T-duality along z: components only, signs do not matter here
    g=dict(f); g.update({(z,a.replace(z,'')):v for a,v in H.items() if z in a}); h={a:v for a,v in H.items() if z not in a}
    G={(a.replace(z,'') if z in a else ''.join(sorted(a+z))):v for a,v in F.items()}
    return g,h,G,[(s.replace(z,'') if z in s else s+z,t) for s,t in src]
D=fmpq(1000,1000); U=dict(zip('123456',(fmpq(n,1000) for n in(-54,71,-296,203,-565,-397))))
def run(name,f,H,F,src,y):
    Y=lambda s: sum((y[a] for a in s),fmpq(0)); S=Y('123456'); t=[]    # terms (coefficient, exponent along u)
    for (a,bc),v in f.items(): t.append((v*v/4,2*D+2*(Y(a)-Y(bc))))
    t.append((al*nu/2,2*D-2*y['5']))                               # the only product f^a_bc f^b_ac
    t+=[(v*v/4,2*D-2*Y(a)) for a,v in H.items()]+[(v*v/4,4*D+S-2*Y(a)) for a,v in F.items()]+[(-v/2,3*D+Y(s)-S/2) for s,v in src]
    n=2*D*D+sum((a*a for a in y.values()),fmpq(0)); V=[sum((v*arb(e)**j for v,e in t),arb(0)) for j in(0,1,2)]; r=V[2]/arb(n)/V[0]
    print('%-6s V = %s   first derivative %s   second derivative/(kinetic norm)/V = %s'%(name,V[0].str(15),V[1].str(3),r.str(15)))
    return V[0].overlaps(arb(1)) and V[1].contains(0) and bool(r<arb(fmpq(-336,100)))
flip=lambda z: {a:(-v if a==z else v) for a,v in U.items()}
ok=[run('O4/D6',f,H,F,src,U),run('O5/D5',*dual('3'),flip('3')),run('O5/D7',*dual('6'),flip('6'))]
print('RESULT an eigenvalue of the mass matrix below -3.36 V at the three solutions:',all(ok))
