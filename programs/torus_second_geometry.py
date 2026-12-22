"""Algebra, lattice, fixed loci, brane leaves for (a),(b),(c) at the solution point (floats) + checks of world-volume equations."""
import math
from torus_second_points import A_,N,dual
from torus_second_equations import d1,ext,wedge,comp,star,R6
X=[float(l.split('=')[1]) for l in open('torus_point60.txt') if '=' in l]; v=dict(zip(N,X)); dat=A_(X)
def br(f,x,y):
    z=[0]*7
    for (a,b,c),w in f.items(): z[a]+=w*(x[b]*y[c]-x[c]*y[b])
    return z
E=lambda **k:[0]+[k.get('e%d'%i,0) for i in R6]
al,nu,c=v['al'],v['nu'],v['c']; w=math.sqrt(-al*nu); print('(a) omega',w,'period 2pi/omega',2*math.pi/w)
f=dat[0]; e5=E(e5=1)
def expad(f,y,t,x,n=60):
    r=x[:]; T=x[:]
    for k in range(1,n):
        T=[t/k*u for u in br(f,y,T)]; r=[p+q for p,q in zip(r,T)]
    return r
print('  exp(period ad e5)-1:',max(abs(p-q) for i in R6 for p,q in zip(expad(f,e5,2*math.pi/w,E(**{'e%d'%i:1})),E(**{'e%d'%i:1}))))
print('  exp(half period ad e5) e1,e2,e3,e4:',[[round(u,6) for u in expad(f,e5,math.pi/w,E(**{'e%d'%i:1}))[1:]] for i in(1,2,3,4)])
D=d1(f); DEF=[max(abs(p-q) for i in R6 for p,q in zip(expad(f,e5,2*math.pi/w,E(**{'e%d'%i:1})),E(**{'e%d'%i:1})))]
print('  H on 123:',comp(dat[1],(1,2,3)),' H^F2 on 12356 = %.6f, dF4 on 12356 = %.6f, t4 = %.6f'%(comp(wedge(dat[1],dat[2][2]),(1,2,3,5,6)),comp(ext(dat[2][4],D),(1,2,3,5,6)),v['t4']),' (H^F0+dF2) on 456 = %.6f'%comp(ext(dat[2][2],D),(4,5,6)))
def world(name,dat,par):
    f,H,F,src=dat; per=[i for i in R6 if i not in par]; g=lambda a,b,c:f.get((a,b,c),0) if b<c else -f.get((a,c,b),0)
    from itertools import combinations as C
    k=max(abs(sum(g(a,n,a) for a in par)) for n in per); h=max([abs(comp(H,t)) for t in C(par,3)] or [0])
    m=len(par); force=max(abs(comp(star(F.get(6-m-1,{})),tuple(par)+(n,))) for n in per); A=star(F.get(6-m+1,{})); gauge=max([abs(comp(A,t)) for t in C(par,m-1)] or [0])
    sub=max(abs(g(n,a,b)) for n in per for a in par for b in par if a<b) if m>1 else 0
    print('  ',name,'subalgebra defect',sub,'mean curvature',k,'H pulled back',h,'RR force',force,'gauge-field source',gauge); DEF.extend([sub,k,h,force,gauge])
world('(a) D6 123',dat,(1,2,3)); b=dual(dat,3,(-1,-1,-1)); cc=dual(dat,6,(1,1,-1)); world('(b) D5 12',b,(1,2)); world('(c) D7 1236',cc,(1,2,3,6))
for name,dd,z,x in(('(b)',b,3,6),('(c)',cc,6,3)):
    f=dd[0]; B=lambda i,j: br(f,E(**{'e%d'%i:1}),E(**{'e%d'%j:1}))
    lam=B(2,5)[z]/B(2,x)[z]; e5p=E(**{'e5':1,'e%d'%x:-lam}); a=br(f,E(e4=1),e5p); e4p=[u/(al*nu) for u in br(f,a,e5p)]; ez=E(**{'e%d'%z:1}); e2=E(e2=1); ex=E(**{'e%d'%x:1})
    m=lambda u:max(abs(t) for t in u)
    chk=[m([p-q for p,q in zip(br(f,e4p,e5p),a)]),m([p-al*nu*q for p,q in zip(br(f,a,e5p),e4p)]),m(br(f,a,e4p))]+[m(br(f,p,q)) for p in(e5p,a,e4p) for q in(e2,ex,ez)]+[m(br(f,e2,ez)),m(br(f,ex,ez))]
    DEF.append(max(chk)); print(name,'e(2)+heis3 defects',max(chk),'[e2,e%d]='%x,[round(t,5) for t in br(f,e2,ex)[1:]],'e4p',[round(t,5) for t in e4p[1:]])
# fixed loci of (x,y,z)->(-x,-y,z) on Heis(Z)\Heis: need k=2xy integer at half-integer x,y
print('fixed circles in heis_3 for lattice [X,Y]=Z^k:',{k:sum((2*x*y*k)%1==0 for x in(0,.5) for y in(0,.5)) for k in(1,2)},'(times 4 in the e(2) factor); (a): 2*2^4 =',2*2**4)
print('RESULT all defects below 1e-12:',max(DEF)<1e-12)
