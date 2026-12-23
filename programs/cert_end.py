# The end ball at Q: reads the line "END sigma=... [..] [..] [..] [..]" printed by orbit.cpp and proves that the end set lies in a ball
# around Q that is trapping and contracting for all sigma in [0,sigma_end]; hence sigma->0 and (u,X,Y,z)->Q as t->infinity.
import sys,re
from flint import arb,arb_mat,ctx
from limit2 import T
from cert_q import F as F0,Q,SC
ctx.prec=160
def pw(a,n):
    r=arb(1)
    for _ in range(n): r=r*a
    return r
def field(sg,x):       # full field in t=-ln s, with its Jacobian in x (exact derivatives)
    u=x[0]; s=sg*sg; t=2+3*s
    D=27*s*s-3*u*s*(8-3*s)-2*u*u*t*t; Du=-3*s*(8-3*s)-4*u*t*t
    q=224*t**3*(1+u)**2*u**4*D; dq=2/(1+u)+4/u+Du/D          # d ln q/du
    val=[];jac=[]
    for i,(n,A,lin) in enumerate((('us',None,0),('v1',1,arb(5)/2),('v2',2,arb(3)/2),('v3',2,arb(1)))):
        N=arb(0);G=[arb(0)]*4
        for (o,k,e),c in T[n].items():
            ex=(k,*e); m=c*pw(sg,o); P=[pw(x[j],ex[j]) for j in range(4)]
            N+=m*P[0]*P[1]*P[2]*P[3]
            for j in range(4):
                if ex[j]:
                    y=m*ex[j]*pw(x[j],ex[j]-1)
                    for l in range(4):
                        if l!=j: y=y*P[l]
                    G[j]=G[j]+y
        if i==0: val.append(-u*N/q); row=[-u*g/q for g in G]; row[0]+= -N/q+u*N/q*dq
        else: val.append(A*N/q-lin*x[i]); row=[A*g/q for g in G]; row[0]-=A*N/q*dq; row[i]-=lin
        jac.append(row)
    return val,jac
def analyse(sigma_end,R):
    b=[float(z) for z in open('bases.txt').read().split('\n')[2].split()]
    S=arb_mat(4,4,[arb(z) for z in b[4:]]); Si=S.inv()
    y=[arb(0,R)]*4; B=[Q[i]+sum((S[i,j]*y[j] for j in range(4)),arb(0)) for i in range(4)]
    sg=arb(sigma_end/2,sigma_end/2*(1+1e-10))
    _,Jb=field(sg,B); G=Si*arb_mat(4,4,[Jb[i][j] for i in range(4) for j in range(4)])*S
    lam=max(float((G[i,i]+sum((abs(G[i,j]+G[j,i])/2 for j in range(4) if j!=i),arb(0))).upper()) for i in range(4))
    f,_=field(sg,list(Q)); g=Si*arb_mat(4,1,f); d=sum(float(abs(g[i,0]).upper())**2 for i in range(4))**0.5*(1+1e-9)
    return lam,d,Si
if __name__=='__main__':
    ln=[l for l in open(sys.argv[1]) if l.startswith('END')][0]; sg=float(re.search(r'sigma=(\S+)',ln).group(1))*(1+1e-12)
    iv=re.findall(r'\[([^,\]]+),([^,\]]+)\]',ln); X=[arb((float(a)+float(b))/2,abs(float(b)-float(a))/2*(1+1e-9)+abs(float(a))*1e-15) for a,b in iv]
    def test(X,show):
        for R in (3e-4,1e-4,3e-5):
            lam,d,Si=analyse(sg,R); w=Si*arb_mat(4,1,[X[i]-Q[i] for i in range(4)]); dist=sum(float(abs(w[i,0]).upper())**2 for i in range(4))**0.5*(1+1e-9)
            ok=lam<0 and d<-lam*R and dist<R
            if show: print('ball of radius %g around Q+: logarithmic norm %.4f, defect %.2e, distance of the end set %.3e -> %s'%(R,lam,d,dist,'VERIFIED' if ok else 'no'))
            if ok: return True
        return False
    assert 'RESULT ALL CHECKS PASSED' in open(sys.argv[1]).read(),'the orbit was not verified'
    assert test(X,True),'the end set is not in a trapping ball'
    assert not test([X[0]*arb('1.01')]+X[1:],False); print('control: an end set with u_s one per cent larger is rejected')
    print('the orbit converges to Q+ as lambda decreases to 1'); print('RESULT ALL CHECKS PASSED')
