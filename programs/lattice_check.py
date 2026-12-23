"""The lattice of Section 7: right-angled pentagon group W, Gamma0=[W,W], the surface S, the two involutions, and the frame of the O5/O7 point."""
import numpy as np,itertools as it
from points import M57
ok=[]; T=lambda n,c:(ok.append(bool(c)),print('%-66s %s'%(n,bool(c))))
G=np.diag([-1.,1,1]); ch=1/np.sqrt(1-np.cos(2*np.pi/5)); sh=np.sqrt(ch**2-1)
n=[np.array([sh,ch*np.cos(2*np.pi*j/5),ch*np.sin(2*np.pi*j/5)]) for j in range(5)]; g=np.array([[x@G@y for y in n] for x in n]); phi=(1+5**.5)/2
T('Gram matrix: 1, 0 (adjacent), -golden ratio (others)',all(abs(g[i,j]-(1 if i==j else 0 if (i-j)%5 in (1,4) else -phi))<1e-12 for i in range(5) for j in range(5)))
r=[np.eye(3)-2*np.outer(x,G@x) for x in n]; I=np.eye(3)
T('r_j in O(2,1), r_j^2=1, (r_j r_j+1)^2=1',all(np.allclose(x.T@G@x,G) and np.allclose(x@x,I) for x in r) and all(np.allclose(np.linalg.matrix_power(r[j]@r[(j+1)%5],2),I) for j in range(5)))
# S=Gamma0\H^2 has the 32 tiles a in (Z/2)^5; the tiles a and a+e_j share a side; vertex v_j,j+1 of a is shared by a+<e_j,e_j+1>
A=list(it.product((0,1),repeat=5)); E=lambda *J:tuple(int(j in J) for j in range(5)); add=lambda a,b:tuple((x+y)%2 for x,y in zip(a,b))
side=lambda a,j:(j,frozenset([a,add(a,E(j))])); vert=lambda a,j:(j,frozenset([a,add(a,E(j)),add(a,E((j+1)%5)),add(a,E(j,(j+1)%5))]))
V={vert(a,j) for a in A for j in range(5)}; Ed={side(a,j) for a in A for j in range(5)}; chi=len(V)-len(Ed)+len(A); print('  vertices, sides, tiles',len(V),len(Ed),len(A),'Euler number',chi,'genus',1-chi//2)
T('1, r_j, r_j+1, r_j r_j+1 have four different images in (Z/2)^5, for each j',all(len({E(),E(j),E((j+1)%5),E(j,(j+1)%5)})==4 for j in range(5)))
act=lambda h,c:(c[0],frozenset(add(h,a) for a in c[1])); tau=E(0,1); fixv=[v for v in V if act(tau,v)==v]; T('half-turn r1 r2 fixes 8 points of S, no side and no tile',len(fixv)==8 and not [e for e in Ed if act(tau,e)==e])
s1=[e for e in Ed if act(E(0),e)==e]; inc={e:[v for v in V if e[1]<=v[1] and v[0] in (e[0],(e[0]-1)%5)] for e in s1}; left=set(s1); circ=0
while left:
    todo=[left.pop()]; circ+=1
    while todo:
        e=todo.pop(); nb=[f for f in left if set(inc[e])&set(inc[f])]; left-=set(nb); todo+=nb
T('reflection r1 fixes 16 sides forming 4 closed geodesics',len(s1)==16 and circ==4)
X1=.5*np.array([[1,0],[0,-1.]]);X2=.5*np.array([[0,1.],[1,0]]);X0=.5*np.array([[0,-1.],[1,0]]); C=lambda x,y:x@y-y@x
T('[X0,X1]=X2, [X0,X2]=-X1, [X1,X2]=-X0',np.allclose(C(X0,X1),X2) and np.allclose(C(X0,X2),-X1) and np.allclose(C(X1,X2),-X0))
D1=np.diag([1,-1.]); J=np.array([[0,-1.],[1,0]]); Ad=lambda m,x:m@x@np.linalg.inv(m)
T('Ad(r1): X1,-X2,-X0 ; Ad(r1 r2): -X1,-X2,X0',all(np.allclose(Ad(D1,x),s*x) for x,s in ((X1,1),(X2,-1),(X0,-1))) and all(np.allclose(Ad(J,x),s*x) for x,s in ((X1,-1),(X2,-1),(X0,1))))
P,Q,R,b,k=map(float,M57[:5]); l1,l3,l4=(-P*Q)**.5,(-Q*R)**.5,(P*R)**.5; e1,e3,e4,e2,e5,e6=l1*X1,l3*X2,l4*X0,k*X0,2**.5*X1,2**.5*X2
T('frame: e1=sqrt(-PQ)X1, e3=sqrt(-QR)X2, e4=sqrt(PR)X0 ; e2=k X0, e5,e6=sqrt2 X1,X2',np.allclose(C(e1,e4),P*e3) and np.allclose(C(e4,e3),R*e1) and np.allclose(C(e3,e1),Q*e4) and np.allclose(C(e5,e6),b*e2) and np.allclose(C(e2,e5),k*e6) and np.allclose(C(e6,e2),k*e5))
# published point m5577+2 of arXiv:2201.04152 (f[1,3,5]=f^1_35 etc.): Killing form values of e1 (in the O5 set 12) and e3 (in the O5 set 34)
f=np.zeros((7,7,7))
for (a,b_,c),v in {(5,1,3):.073946,(5,2,4):-.0016865,(6,1,3):.24134,(6,2,4):-.02824,(1,3,5):-.25493,(1,3,6):.015225,(2,4,5):.15877,(2,4,6):-.048646,(3,1,5):.18839,(3,1,6):-.011251,(4,2,5):.01366,(4,2,6):-.0041853}.items(): f[a,b_,c]=v; f[a,c,b_]=-v
K=[np.trace(f[:,a,:]@f[:,a,:]) for a in (1,3)]; print('  m5577+2: Killing form on e1, e3: %.4f %.4f'%tuple(K)); T('both O5 sets of m5577+2 contain a non-compact generator',min(K)>.01)
print('RESULT all true:',all(ok))
