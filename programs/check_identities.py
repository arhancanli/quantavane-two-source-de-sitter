"""Program 2 (exact, Python standard library only): the algebraic identities and the polynomial inequalities of the proof of
Theorem A, as identities between polynomials with rational coefficients in all parameters (n, K, k^2, l, ...).
In this file a stands for alpha, b for r alpha', t, g, E, Y, w for the letters of Section 5, and e, s, X, B for those of Section 4.
Controls: three changed identities must be rejected."""
from fractions import Fraction as Q
class P:
    def __init__(s,d=None): s.d={k:v for k,v in (d or {}).items() if v}
    def __add__(s,o):
        o=L(o); d=dict(s.d)
        for k,v in o.d.items(): d[k]=d.get(k,0)+v
        return P(d)
    __radd__=__add__
    def __neg__(s): return P({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-L(o))
    def __rsub__(s,o): return L(o)-s
    def __mul__(s,o):
        o=L(o); d={}
        for a,v in s.d.items():
            for b,w in o.d.items():
                m=dict(a)
                for x,e in b: m[x]=m.get(x,0)+e
                k=tuple(sorted((x,e) for x,e in m.items() if e)); d[k]=d.get(k,0)+v*w
        return P(d)
    __rmul__=__mul__
    def __pow__(s,n):
        r=L(1)
        for _ in range(n): r=r*s
        return r
    def zero(s): return not s.d
    def diff(s,x):
        d={}
        for k,v in s.d.items():
            m=dict(k); e=m.get(x,0)
            if e: m[x]=e-1; kk=tuple(sorted((a,b) for a,b in m.items() if b)); d[kk]=d.get(kk,0)+v*e
        return P(d)
    def sub(s,**r):
        t=L(0)
        for k,v in s.d.items():
            z=L(v)
            for x,e in k: z=z*(r[x] if x in r else V(x))**e
            t=t+z
        return t
    def deg(s,x): return max([dict(k).get(x,0) for k in s.d] or [0])
    def neg(s): return [(k,v) for k,v in s.d.items() if v<0]
def L(o): return o if isinstance(o,P) else P({():Q(o)})
def V(x): return P({((x,1),):Q(1)})
half=Q(1,2); n,K,m,x,y,a,b=map(V,'n K m x y a b'.split()); c=half*n*(n+1); k2=m+n*K; f=K-y-x; H=m+c*x
D=lambda p:(1-n)*x*p.diff('x')+2*y*p.diff('y')            # D = r d/dr,  x = 2M/r^(n-1), y = lambda r^2
ok=[]
def zero(name,p): assert p.zero(),(name,list(p.d.items())[:3]); ok.append(name)
def pos(name,p): assert not p.neg() and p.d,(name,p.neg()[:4]); ok.append(name)
# --- 1. Kodama-Ishibashi potential V_S = f Qs/(16 r^2 H^2) (hep-th/0305147, (3.6)-(3.7)); first deformation S1 = f h'/h, h = r^(n/2-1) H
Qs=-1*(n**3*(n+2)*(n+1)**2*x**2-12*n**2*(n+1)*(n-2)*m*x+4*(n-2)*(n-4)*m**2)*y+n**4*(n+1)**2*x**3+n*(n+1)*(4*(2*n*n-3*n+4)*m+n*(n-2)*(n-4)*(n+1)*K)*x**2-12*n*((n-4)*m+n*(n+1)*(n-2)*K)*m*x+16*m**3+4*K*n*(n+2)*m**2
p1=(n-2)*H+2*D(H); lead=2*m-(n+1)*(n-2)*x
zero('V_S + f S1\' - S1^2 = f k^2 [2m-(n+1)(n-2)x]/(2 r^2 H)', Qs+8*H*D(f*p1)-8*f*p1*D(H)-8*H*f*p1-4*f*p1**2-8*H*k2*lead)
# --- 2. second deformation S = f (h'/h + a/r), a = a(r), b = r a':  V_S + f S' - S^2 = f C / r^2
C2nH=2*k2*(2*(n-1)*m-(n-2)*H)+2*n*H*a*((n+1)*x-2*K)+2*n*f*(a*((n+1)*H-2*(n-1)*m)+H*b-H*a**2)
zero('V_S + f S\' - S^2 = f C/r^2', n*k2*lead+2*n*H*(D(f)*a+f*b-f*a)-2*n*f*p1*a-2*n*H*f*a**2-C2nH)
# --- 3. AdS (y = -r^2): a = A/(K+r^2), A = t/g, g = 1/x_h, t^2+(n-1)t = k^2 g, E = 1/(g(K+r^2)), Y = (r_h/r)^(n-1), x = Y/g
t,g,E,Y,gi,Ei=map(V,'t g E Y gi Ei'.split()); red=lambda p:reduce_inv(p)
def reduce_inv(p):
    d={}
    for k,v in p.d.items():
        q=dict(k)
        for u,w in (('g','gi'),('E','Ei')):
            j=min(q.get(u,0),q.get(w,0)); q[u]=q.get(u,0)-j; q[w]=q.get(w,0)-j
        kk=tuple(sorted((s,e) for s,e in q.items() if e)); d[kk]=d.get(kk,0)+v
    return P(d)
mu=t*t+(n-1)*t-n*K*g; tau=t-2*K*g; de=1-E
Dp=mu*t*de+Y*(mu*E*(2*n+tau*E)+c*t*de-(n*n-1)*(t-1))+c*E*Y**2*(2+tau*E)
sub=dict(m=mu*gi,x=Y*gi,y=K-gi*Ei,a=t*E,b=-2*t*E*(1-K*g*E))
zero('AdS: g^2 H C = t * D(E,Y)', red(C2nH.sub(**sub)-2*n*t*gi*gi*Dp))
# case t>1, K=1 or 0: mu >= (t-1)(t+n) and 1/Y >= 1+(n-1)(1-E)/2 and tau >= -1 give D/Y >= (t-1)*B1 + c t de - (n^2-1)(t-1); certificate with t=1+T, n=2+v, 1-E = d/(1+d)
T,v,d=map(V,'T v d'.split()); w=V('w')   # w = 1-E
low=(t-1)*(t+n)*(t*w*(1+half*(n-1)*w)+(2*n-1)*(1-w))+c*t*w-(n*n-1)*(t-1)
def frac(p,var,num,den):                 # substitute var = num/den and multiply by den^deg
    N=p.deg(var); r=L(0)
    for k,cf in p.d.items():
        q=dict(k); e=q.pop(var,0); r=r+P({tuple(sorted(q.items())):cf})*num**e*den**(N-e)
    return r
cert=frac(low.sub(t=1+T,n=2+v),'w',d,1+d)
pos('AdS: lower bound for t>1, K=1 or 0: all 24 coefficients nonnegative', cert)
g1=n-(Q(3,2)*n-2)*w+half*(n-1)*w*w
zero('AdS: bracket at t=1', w+half*(n-1)*w*w+(2*n-1)*(1-w)+half*n*w-(n-1)-g1)
pos('AdS: bracket > 0 on 0<=w<=1, n>=2', frac(g1.sub(n=2+v),'w',d,1+d)); 
# --- 4. de Sitter / flat, K=1: a = l e, e = 1/(1-beta y), beta=1/(1+B), B = l/(l+n-3), m = (l-1)(l+n), X = x e
l,e,X,B,ei=map(V,'l e X B ei'.split()); s=e-1; ml=(l-1)*(l+n)
Pp=ml*e*(l-2)*B*s*s+X*(ml*e*(2*n+(l-2)*e)+c*(l-2)*B*s*s-(n*n-1)*(l-1)-n*(n*n-1)*B*s)+c*X*X*(l+(l-2)*s)
z=C2nH.sub(K=L(1),m=ml,x=X*ei,y=1-(1+B)*ei+B,a=l*e,b=2*l*e*(e-1))*e-2*n*l*Pp
def rede(p):
    d0={}
    for k,cf in p.d.items():
        q=dict(k); j=min(q.get('e',0),q.get('ei',0)); q['e']=q.get('e',0)-j; q['ei']=q.get('ei',0)-j; kk=tuple(sorted((u,i) for u,i in q.items() if i)); d0[kk]=d0.get(kk,0)+cf
    return P(d0)
z=rede(z)                                 # B (l+n-3) = l : check by substituting B = l/(l+n-3)
zero('dS: e H C = l * P(s,X)', rede(frac(z,'B',l,l+n-3)))
pp=dict(l=2+T,n=2+v)
pos('dS: constant part of X-coefficient', ((l+n)*(2*n+l-2)-(n*n-1)).sub(**pp))
pos('dS: s part of X-coefficient', (2*(l-1)*(l+n)*(l+n-3)-(n*n-1)*l).sub(**pp))
# --- 5. K=-1, M>0
q5=n*t*t-(n-1)*t+(n*n-1); zero('K=-1, w<1/2', n*(t*t+(n-1)*t)-(n*n-1)*(t-1)-q5); pos('K=-1, w<1/2 positive', q5.sub(t=1+T,n=2+v))
# --- 6. boundary identities at AdS infinity: (2H - n r f')+2nf = 2k^2
zero("2H - n r f' + 2 n f = 2 k^2", 2*H-n*D(f)+2*n*f-2*k2)
# --- 7. controls: the same tests must reject changed statements
ctl=0
for name,p in (('potential with one changed coefficient',Qs+x*m**3+8*H*D(f*p1)-8*f*p1*D(H)-8*H*f*p1-4*f*p1**2-8*H*k2*lead),
               ('AdS identity with n^2-2 in place of n^2-1',red(C2nH.sub(**sub)-2*n*t*gi*gi*(Dp-Y*(t-1)))),
               ('identity at infinity with the wrong sign of f',2*H-n*D(f)-2*n*f-2*k2)):
    assert not p.zero(),name; ctl+=1
for o in ok: print('ok ',o)
print(len(ok),'exact identities and inequalities verified; controls:',ctl,'changed identities rejected')
print('RESULT ALL CHECKS PASSED')
