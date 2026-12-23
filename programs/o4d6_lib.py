"""Forms on a six-dimensional Lie algebra, and the four-dimensional potential of a solution with O4-planes along e4 as a series along a line in field space.
Works over any commutative ring that contains HALF (fractions, polynomials over Q, balls).  Conventions of Section 2 of the paper."""
HALF=None                                  # 1/2 in the ring; set by the program that imports this file
R6=range(1,7)
def add(o,t,v):
    if len(set(t))<len(t): return
    t=list(t); s=1
    for i in range(len(t)):
        for j in range(len(t)-1-i):
            if t[j]>t[j+1]: t[j],t[j+1]=t[j+1],t[j]; s=-s
    t=tuple(t); o[t]=o.get(t,0)+s*v
def form(c):                               # {'125':x} means x e^125
    o={}
    for k,v in c.items(): add(o,tuple(map(int,k)),v)
    return o
def lin(*p):
    o={}
    for c,w in p:
        for k,v in w.items(): o[k]=o.get(k,0)+c*v
    return o
def wedge(a,b):
    o={}
    for k,v in a.items():
        for l,w in b.items(): add(o,k+l,v*w)
    return o
def dot(a,b): return sum((v*b[k] for k,v in a.items() if k in b),0)
def alg(c):                                # {'145':x} means f^1_45 = x, that is [e4,e5] = x e1 + ...
    f={}
    for k,v in c.items():
        a,b,g=map(int,k); f[a,b,g]=f.get((a,b,g),0)+v; f[a,g,b]=f.get((a,g,b),0)-v
    return f
def d(w,f):
    o={}
    for k,v in w.items():
        for i,a in enumerate(k):
            for (x,b,c),fv in f.items():
                if x==a and b<c: add(o,k[:i]+(b,c)+k[i+1:],-v*fv*(-1)**i)
    return o
# --- the change e^a -> (exp x h)^a_b e^b of the frame, metric h symmetric
def act(w,h):
    o={}
    for k,v in w.items():
        for i in range(len(k)):
            for b in R6:
                x=h.get((k[i],b),0)
                if x!=0: add(o,k[:i]+(b,)+k[i+1:],-v*x)
    return o
def actf(f,h):
    o={}
    for (a,b,c),v in f.items():
        for x in R6:
            for key,y in (((x,b,c),h.get((x,a),0)),((a,x,c),-h.get((b,x),0)),((a,b,x),-h.get((c,x),0))):
                if y!=0: o[key]=o.get(key,0)+y*v
    return o
def ser(w0,w1,w2,h,A=act):                 # orders 0, 1, 2 in x of the changed form w0 + x w1 + x^2 w2
    a=A(w0,h); return w0,lin((1,w1),(1,a)),lin((1,w2),(1,A(w1,h)),(HALF,A(a,h)))
def nrm(s): return dot(s[0],s[0]),2*dot(s[0],s[1]),2*dot(s[0],s[2])+dot(s[1],s[1])
def cross(s):                              # f^b_ac f^a_bc
    c=lambda p,q: sum((v*q.get((b,a,g),0) for (a,b,g),v in p.items()),0)
    return c(s[0],s[0]),2*c(s[0],s[1]),2*c(s[0],s[2])+c(s[1],s[1])
def times(p,c): return p[0],p[1]+c*p[0],p[2]+c*p[1]+HALF*c*c*p[0]      # times exp(c x)
def sym(c):                                # {'56':x} -> symmetric matrix
    h={}
    for k,v in c.items(): i,j=map(int,k); h[i,j]=v; h[j,i]=v
    return h
def potential(P,X):
    """P=(f,H,F2,F4,t4,[(T,j),...]): each D6 set has t6=-T and the unit three-form j of its transverse directions.  X=(d,h,B,C): dilaton, metric, B, RR potentials (one- and three-forms).
    Returns V, V', V'' at the point along the line x -> x X."""
    f,H,F2,F4,t4,sets=P; dd,h,B,C=X; C1={k:v for k,v in C.items() if len(k)==1}; C3={k:v for k,v in C.items() if len(k)==3}
    g2=d(C1,f); g4=lin((1,d(C3,f)),(-1,wedge(H,C1)))
    fs=ser(f,{},{},h,actf); n,x,q=nrm(fs),cross(fs),nrm(ser(H,d(B,f),{},h)); p,r=nrm(ser(F2,g2,{},h)),nrm(ser(F4,lin((1,g4),(1,wedge(B,F2))),wedge(B,g2),h))
    tr=sum((h.get((i,i),0) for i in R6),0); q2=HALF*HALF; o=[0,0,0]
    L=[([n[i]*q2*HALF+x[i]*q2+q[i]*q2 for i in range(3)],2*dd),([(p[i]+r[i])*q2 for i in range(3)],4*dd+tr),([-HALF*t4,0,0],3*dd-HALF*tr+h.get((4,4),0))]
    for T,j in sets: s=nrm(ser(j,{},{},h)); s1=s[1]*HALF; L.append(([HALF*T,HALF*T*s1,HALF*T*(s[2]-s1*s1)*HALF],3*dd+HALF*tr))
    for w,c in L:
        m=times(w,c)
        for i in range(3): o[i]=o[i]+m[i]
    return o[0],o[1],2*o[2]
# --- the normal form of a solution with ad_{e4} of rank one: [e4,e5]=a e1, D6-branes along e1,e2,e3
FIELDS=['a','al','tau']+[k+i for k in 'bzcpu' for i in '123']+['q1','q2','l1','l2','g','w','h']
def normal_form(v):
    g=v.get
    f=alg({'145':g('a'),'415':g('al'),'425':g('b1'),'435':g('b2'),'465':g('b3')})
    H=form({'125':g('z1'),'135':g('z2'),'156':-g('z3'),'356':-g('c1'),'256':g('c2'),'235':g('c3'),'236':g('h')})
    F2=form({'15':g('w'),'16':g('tau'),'25':g('l1'),'35':g('l2'),'36':g('u1'),'26':-g('u2'),'23':g('u3')})
    F4=form({'1234':g('p3'),'1246':g('p2'),'1346':-g('p1'),'1245':g('q1'),'1345':g('q2'),'2346':g('g')})
    return f,H,F2,F4,form({'456':1})
def tilt_form(v,M,N):
    """C(M,N) of the paper and the two numbers s2, s3; M, N have the components (1,4,2,3)."""
    g=v.get; z=0*g('a')
    def asym(c):
        U=[[z]*4 for _ in range(4)]
        for (i,j),x in c.items(): U[i][j]=U[i][j]+x; U[j][i]=U[j][i]-x
        return U
    UH=asym({(0,1):-g('al'),(1,2):g('b1'),(1,3):g('b2'),(0,2):g('z1'),(0,3):g('z2'),(2,3):g('c3')}); VH=asym({(2,3):g('h')}); uH=(-g('z3'),-g('b3'),g('c2'),-g('c1'))
    UF=asym({(2,3):g('tau'),(0,2):g('u1'),(0,3):g('u2'),(0,1):g('g'),(1,2):-g('p1'),(1,3):-g('p2')}); VF=asym({(2,3):-g('w'),(0,3):g('l1'),(0,2):-g('l2'),(1,3):g('q1'),(1,2):-g('q2')}); uF=(-g('u3'),g('p3'),z,z)
    A=[uH[j]-sum(N[i]*UH[i][j] for i in range(4))+sum(M[i]*VH[i][j] for i in range(4)) for j in range(4)]; S=lambda x:x*x
    w3=lambda i,j,k: sum(m[i]*U[j][k]-m[j]*U[i][k]+m[k]*U[i][j] for m,U in ((M,UF),(N,VF))); w2=lambda m: sum(S(m[i]*uF[j]-m[j]*uF[i]) for i in range(4) for j in range(i))
    return sum(S(x) for x in A)+S(w3(0,2,3))+S(w3(1,2,3))+w2(M)+w2(N),w3(0,1,2),w3(0,1,3)
def tilt_direction(M,N,C2,C3,sB=1):        # the direction X: d=1, h55=h66=-1, h5i=M_i, h6i=N_i, B45=2 M_4, B46=2 N_4, C126, C136
    return 1,sym({'55':-1,'66':-1,'51':M[0],'52':M[2],'53':M[3],'61':N[0],'62':N[2],'63':N[3]}),form({'45':sB*2*M[1],'46':sB*2*N[1]}),form({'126':C2,'136':C3})
U3=(3,sym({'44':1,'11':-1,'22':-1,'33':-1,'55':-1,'66':-1}),{},{})        # three times the direction u
