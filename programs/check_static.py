"""Program 2. Floating point, standard library only, separate from the proofs. Input: the metric function f and the static equation of the master
field Phi_-. No deformation and no trial function of the paper is used. The static solution that is regular at the event horizon is followed
outwards as an angle, u = R sin(th), f u' = R cos(th). A zero of u means a growing mode (Sturm), no zero means none. For extremal holes beyond
the near-horizon bound u oscillates at the horizon; this is read off the near-horizon formula (code 99) and is not a counted zero.
usage: python3 check_static.py [small|full] [cpu seconds] [step]   (small is the default and stops by itself after 1.7 s of cpu time)"""
import math, sys, time
def zeros(n,k,q,y=None,K=1,eps=0.06):
    """k = l for K = 1; for K = 0, -1 the eigenvalue is k2 = k*k. y=None: extremal hole; else y = |Lambda| term, y > 0 anti-de Sitter"""
    N=n-1
    if y is None: x=2*(K+n*q)/(n+1); y=N*(q-K)/(n+1); ext=True
    else: x=K+y+q; ext=False
    k2=k*(k+N) if K==1 else k*k; m=k2-n*K
    a=(x+math.sqrt(x*x+16*m*q/(n+1)**2))/2; B=n*(n+1)/2*a
    def all_(r):
        s=r**-N; H=m+B*s; f=K+y*r*r-x*s+q*s*s
        return f,k2*(2*m-(n+1)*(n-2)*a*s)/(2*H),(n/2-1-N*B*s/H)/r
    def rhs(r,th):
        f,U,g=all_(r); c,s=math.cos(th),math.sin(th); return c*c-s*(f*U/(r*r)*s+2*f*g*c)
    e0=2e-3*min(1,n*q-1 if K==1 else 1) if ext else 1e-6; r=1+e0; f,U,_=all_(1.0)
    if ext:
        f2=N*(n*q-K); D=0.25+U/f2
        if D<0: return 99                       # u oscillates at the horizon: infinitely many zeros
        th=math.atan2(1.0,f2*e0*(math.sqrt(D)-0.5))
    else: th=math.atan2(1.0,all_(r)[0]*U/(2*y+N*x-2*N*q))
    cnt=0; steps=0; past=False; top=0.                     # past = f has passed its maximum; top = its largest value so far
    for i in range(20000):
        f,U_,_=all_(r); top=max(top,f); past=past or (y<0 and f<.5*top)
        if (past and f<1e-4*top) or r>60: break
        steps+=1
        fp=abs(2*y*r+N*x*r**(-N-1)-2*N*q*r**(-2*N-1))+1e-12; dt=eps*min(1/fp,r/f,r/math.sqrt(f*(abs(U_)+1e-9)))
        F_=lambda z:all_(z)[0]
        rm=r+dt/2*F_(r+dt/4*f); rn=r+dt*F_(rm)
        k1=rhs(r,th); a2=rhs(rm,th+dt*k1/2); a3=rhs(rm,th+dt*a2/2); a4=rhs(rn,th+dt*a3); th+=dt*(k1+2*a2+2*a3+a4)/6; r=rn
        if th>=math.pi: cnt+=1; th-=math.pi
    assert steps>50 and (r>60 or past),('did not reach the outer end',n,k,q,y,K,steps,r)
    if y<0 and math.sin(th)*math.cos(th)<0: cnt+=1   # u is linear in r_* near the cosmological horizon: one more zero to come
    return cnt
EPS=float(sys.argv[3]) if len(sys.argv)>3 else .06   # step; the answer must not depend on it
mode=sys.argv[1] if len(sys.argv)>1 else 'small'; cap=float(sys.argv[2]) if len(sys.argv)>2 else 1.7; full=mode=='full'
q1,q2=(67-4*math.sqrt(10))/108,(67+4*math.sqrt(10))/108
J=[]                                            # (label, arguments, predicted growing mode)
for j in range(148 if full else 49): J.append(('D=6 extremal',(4,2,.255+(.005 if full else .015)*j),q1<.255+(.005 if full else .015)*j<q2))
for n in range(5,41) if full else (5,6,7,8,10,14,20,30):
    for j in range(1,32) if full else range(1,20,2): J.append(('D>=7 extremal',(n,2,1/n+(1-1/n)*j*(.03 if full else .05)),True))
for n in range(4,13):                           # close to the Nariai limit: y = -(1-1e-3) * Nariai value
    N=n-1; qN=2/(N*(n-2))
    for q in (0.,.5*qN,.9*qN,1.1*qN,1.3*qN):
        if q<.97/n: J.append(('near Nariai',(n,2,q,-N*(1-q)/(n+1)*(1-1e-3)),q>qN))
for K,k in ((1,2),(1,1.3),(1,1.05),(1,5),(0,.4),(0,3),(-1,.3),(-1,2.5)) if full else ((1,2),(1,1.1),(0,.5),(-1,1.)):
    for n in (2,3,4,5,6,9,14) if full else (3,4,6,9):
        for y in (.02,.3,1.5,8.,50.) if full else (.05,1.5,8.):
            qe=(n+1)*y/(n-1)+K
            for fr in (0.,.3,.6,.9,.99) if full else (0.,.6,.97):
                if qe>0: J.append(('charged AdS K=%d'%K,(n,k,fr*qe,y,K),False))
res={}; bad=[]; t0=time.process_time(); done=0
for lab,ar,pred in J:
    if time.process_time()-t0>cap: break
    z=zeros(*ar,eps=EPS); done+=1; c=res.setdefault(lab,[0,0,0]); c[0]+=1; c[1]+=z==99; c[2]+=0<z<99
    if (z>0)!=pred: bad.append((lab,ar,z))
print('cases',done,'of',len(J))
for lab,(a,b,c) in res.items(): print(f'  {lab:20s} holes {a:4d}  oscillating at the horizon {b:4d}  with a counted zero {c:4d}  without {a-b-c:4d}')
print('not as predicted:',bad[:8],len(bad)); good=not bad and done==len(J)
# controls: two false predictions must be contradicted by the same results
a,b,c=res.get('D=6 extremal',[0,0,0])
c1=a-b-c>0; print('  control: "every extremal hole in D = 6 has a growing mode" is contradicted by',a-b-c,'holes')
a,b,c=res.get('near Nariai',[0,0,0]); c2=0<c<a; print('  control: near the Nariai limit both answers occur:',c,'with and',a-c,'without a zero')
print('RESULT','ALL CHECKS PASSED' if good and c1 and c2 else 'FAILED or incomplete')
