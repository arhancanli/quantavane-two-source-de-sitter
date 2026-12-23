"""Section 14, Proposition 19: second program, no code shared with torus_dual_frame_exclusion.py.  Exact rational simplex method (Bland's rule), no floating point.
Unknown logarithms: l and y (the two circles of P, kept apart here), k (central circle used for the dualities), a,b (the other central lengths), n=log n_1>=0, s=log(g_s/(n_1 l))>=0.
Question for each frame: is there a direction in which -log(coupling) and all log(lengths) are positive?  Constraints: n>=0, s>=0, k+a+b+l<=0 (Proposition 18), l=y (P is hexagonal or square).
Also counted: the frames up to an exchange of the two circles of P; and a control without Proposition 18, which must leave feasible frames."""
from fractions import Fraction as Q
N=7; E=[[Q(int(i==j)) for j in range(N)] for i in range(N)]; l,y,k,a,b,n,s=E
def simplex(A,rhs,c):                                              # max c.x, A x <= rhs, x>=0, rhs>=0
    m,q=len(A),len(c); T=[list(map(Q,A[i]))+[Q(int(i==j)) for j in range(m)]+[Q(rhs[i])] for i in range(m)]; z=[-Q(v) for v in c]+[Q(0)]*(m+1); B=[q+i for i in range(m)]
    while True:
        j=next((j for j in range(q+m) if z[j]<0),None)
        if j is None: return z[-1]
        i=min((T[i][-1]/T[i][j],B[i],i) for i in range(m) if T[i][j]>0)[2]; pv=T[i][j]; T[i]=[v/pv for v in T[i]]; B[i]=j
        for h in range(m):
            if h!=i and T[h][j]: f=T[h][j]; T[h]=[p-f*t for p,t in zip(T[h],T[i])]
        f=z[j]; z=[p-f*t for p,t in zip(z,T[i])]
def feasible(strict,weak):                                         # max t with strict.x>=t, weak.x>=0, |x_i|<=1
    A=[[-v for v in r]+list(r)+[1] for r in strict]+[[-v for v in r]+list(r)+[0] for r in weak]; rhs=[0]*len(A)
    for i in range(N): A.append([int(i==j) for j in range(N)]*2+[0]); rhs.append(1)
    return simplex(A,rhs,[0]*(2*N)+[1])>0
def L(*t): return [sum(Q(c)*v[i] for c,v in t) for i in range(N)]
neg=lambda v: L((-1,v))
def Tdual(f,i): R=list(f[2]); G=L((1,f[1]),(-1,R[i])); R[i]=neg(R[i]); return 'B' if f[0]=='A' else 'A',G,R
def Sdual(f): return 'B',neg(f[1]),[L((1,v),(-Q(1,2),f[1])) for v in f[2]]
def lift(f): return [L((Q(2,3),f[1]))]+[L((1,v),(-Q(1,3),f[1])) for v in f[2]]
def flip(f): m=lift(f); r=m[3]; m[3]=m[0]; return 'A',L((Q(3,2),r)),[L((1,v),(Q(1,2),r)) for v in m[1:]]
MV=[('TP',lambda f:Tdual(Tdual(f,0),1)),('Tk',lambda f:Tdual(f,2)),('S',Sdual),('Xk',flip)]
def orbit():
    f0=('A',L((1,n),(1,l),(1,s)),[l,y,k,a,b,L((1,k),(1,a),(1,b),(-1,n))]); seen={repr(f0)}; O=[('IIA',f0)]
    for nm,f in O:
        for lab,fn in MV:
            if (lab=='S' and f[0]!='B') or (lab=='Xk' and f[0]!='A'): continue
            h=fn(f)
            if repr(h) not in seen: seen.add(repr(h)); O.append((nm+'.'+lab,h))
    return O
def swap(f): R=list(f[2]); R[0],R[1]=R[1],R[0]; return f[0],f[1],R
O=orbit(); keys={repr(f) for _,f in O}; pairs=sum(repr(swap(f)) in keys for _,f in O); classes=len({min(repr(f),repr(swap(f))) for _,f in O})
print('frames with the circles of P named: %d; the exchange of the two circles maps %d of them to frames of the list; classes: %d'%(len(O),pairs,classes))
p17=[L((-1,k),(-1,a),(-1,b),(-1,l))]; eq=[L((1,l),(-1,y)),L((1,y),(-1,l))]; res=[]
for title,weak in (('with Propositions 14 and 18',[n,s]+p17+eq),('control, Proposition 14 only',[n,s]+eq)):
    bad=[nm for nm,f in O if feasible([neg(f[1])]+f[2],weak)]; M={}
    for nm,f in O:
        if f[0]=='A':
            m=lift(f); key=repr(sorted(m)); 
            if key not in M: M[key]=(nm,feasible(m,weak))
    res.append((len(bad),sum(v for _,v in M.values()),len(M))); print(title,': ten-dimensional frames that allow control %d'%len(bad),bad,'; eleven-dimensional %d of %d'%(res[-1][1],len(M)),[q for q,v in M.values() if v])
print('RESULT frames %d (%d classes) + %d; allowed: %d and %d; control without Proposition 18: %d and %d'%(len(O),classes,res[0][2],res[0][0],res[0][1],res[1][0],res[1][1]))
