"""Rank one, exact over Q: every line of system_S.txt (99) and system_U.txt (94), read as the C++ programs read it, holds at every solution.  constraints.txt gives for each line its text and in brackets the combination of
the relations r_X of fields.py that equals the left side ([def]: zero by the definition of the variables).  The values of the variables are inserted as polynomials in the 15 letters and e = N^(-1/2), R = 1/rho,
tn = n^(-1/2), jX = 1/Xq; an expression vanishes if it does after multiplication by powers of N, rho, n, Xq (all > 0).  Lambda = 1.  Control: every line with one coefficient changed at random must fail."""
import os,random,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import fields as f; from fields import HERE; from flint import fmpq_mpoly_ctx, Ordering
LET='n a b gl h k x y z p F c q w T e R tn jX'.split(); ctx=fmpq_mpoly_ctx.get(LET,Ordering.degrevlex); one=ctx.constant(1); n,a,b,gl,h,k,x,y,z,p,F,c,q,w,T,e,R0,tn,jX=ctx.gens(); ni=tn*tn
mp_=dict(x=x,y=y,z=z,n=n,p=p,a=a,b=b,F=F,g=gl,h=h,k=k,c=c,q=q,w=w,T=T,t=0*one,L=one); lift=lambda v:v.compose(*[mp_[i] for i in f.N],ctx=ctx)
s,sg,r,u,N,m,D,W,t1,Th1,Th2,Th,P,Pi,C,Q3,Q1,f2,O,nu=map(lift,(f.s,f.sg,f.r,f.u,f.NN,f.m,f.D,f.W,f.t1,f.Th1,f.Th2,f.Th,f.P,f.Pi,f.C,f.Q3,f.Q1,f.f2,f.O,f.nu)); H=h+n*k
REL={'r_'+i:lift(v) for i,v in f.REL.items() if i!='n*K1'}; REL['r_R1']=lift(f.R1); REL['r_E12']=lift(f.E12); REL['r_K1']=(1-h)*(f2*(h*(1+s)+k*ni)-2*C)-34
def zero(E,rho):
    ts=[([int(i) for i in ee],cf) for ee,cf in E.terms()]; jm=max([t_[0][18] for t_ in ts],default=0); assert jm<=1; cl={}
    for ee,cf in ts: cl.setdefault((ee[15]%2,ee[17]%2),{}).setdefault((ee[15]//2,ee[17]//2,ee[16],ee[18]),{})[tuple(ee[:15])+(0,)*4]=cf
    if jm:                                     # E = A + B jX, multiplied by Xq
        E2=0*one
        for (o1,o2),d_ in cl.items():
            for (i1,i2,i3,i4),pp in d_.items(): E2+=ctx.from_dict(pp)*e**(o1+2*i1)*tn**(o2+2*i2)*R0**i3*(one if i4 else nu*p*p*e*e*(R0 if rho!=1 else 1))
        return zero(E2,rho)
    for d_ in cl.values():
        m1,m2,m3=(max(k_[i] for k_ in d_) for i in range(3)); tot=0*one
        for (i1,i2,i3,_),pp in d_.items(): tot+=ctx.from_dict(pp)*N**(m1-i1)*n**(m2-i2)*(1-n)**(m3-i3)
        if tot!=0: return False
    return True
def values(S):
    rho,R=(1-n,R0) if S else (one,one); lam=R*R*ni*e*e; el=ni*e*e; ep=R*el; V=n*N-2*u; g=sg*R; ie=rho*N*e
    v=dict(n=n,rho=rho,lam=lam,T=T,Th1=Th1,Th2=Th2,V=V,Q3=Q3,W=W,qq=q*q,s=s,A=40-2*V-2*T-Th-Q1,g=g,X=x*e,Y=y*e,Z=z*e,d=D*ni,Pp=P*ep,Np=n*n*p*p*(1+s)*ep,K2=f2*k*k*ep,B=f2*k*ep,Ph=n*f2*ep,k=k,mp=m*ep,Cq=n*C*ep,Xq=n*nu*p*p*ep,H=H,h=h,
     kap=(nu-H*H)*ni,g2=O*ni,eta2=(1-h*h)*ni,nu=nu,Q1=Q1,a=a,b=b,c1=c*ie,r1=r*ie,q1=q*ie,w2=w*w,Pis=Pi*el,cc=c*c,rr=r*r,a2=a*a,b2=b*b,bw=b*b*w*w,u2=2*x*z*e*e,t1=t1,ay=n*a*y,Vx=n*(x-z)**2,Vy=n*y*y,Pd=Pi-c*c-q*q-w*w,ex=x*x*D-2*u,ez=z*z*D-2*u,u=u,
     I2=s*P+b*b*w*w,I3=P,u4=2*u-2-T,eta=(1-h)*ni,km=1-k,I5=(1-h*h)*(1+s)-k*k,iX=jX,e8=8-T,aP=a*a*P,bP=b*b*P)
    if S: v.update(y1=(1-g)*ni,pc=(p*p+C)*ep,gm=1-g); v['R2']=ep*(8-Th+Q1)+n*(v['g2']+1)*v['y1']-2*n*v['g2']*v['mp']; v['pf']=2*v['pc']+v['Np']-ep*(10+W)
    else: v.update(sl=tn*e,ays=tn*e*n*a*y,Pds=el*(Pi-c*c-q*q-w*w))
    env=dict(REL); env.update(n=n,a=a,b=b,h=h,k=k,x=x,y=y,z=z,p=p,c=c,q=q,s=s,W=W,nu=nu,H=H,T=T,P2=nu*p*p,e=e,R=R,ni=ni,el=el,ep=ep,jX=jX); env['NA']=REL['r_E11']+REL['r_E22']+y*REL['r_E12']+REL['r_Q3']; env['j']=REL['r_J']+REL['r_II']; return v,env,rho
def readc(fn):
    L=open(HERE+'/'+fn).read().split('\n'); nv,nc=map(int,L[0].split()); V=L[1].split(); i=2; C=[]; assert len(V)==nv
    for _ in range(nc):
        nm,M=L[i].split(); i+=1; d={}
        for __ in range(int(M)): t_=list(map(int,L[i].split())); i+=1; k_=tuple(sorted(zip(t_[2::2],t_[3::2]))); assert len(k_)==t_[1] and len(t_)==2+2*t_[1]; d[k_]=d.get(k_,0)+t_[0]
        C.append((nm,d))
    assert not [l for l in L[i:] if l.strip()]; return V,C
tab={}
for l in open(HERE+'/constraints.txt'):
    if l[0] in 'SU': sy,nm,rest=l.split(None,2); i=rest.rindex('['); tab[(sy,nm)]=(rest[:i].split(' = 0')[0].replace('^','**'),rest[i+1:rest.rindex(']')].replace('^','**'))
if __name__=='__main__':
    allok=REL['r_K1']*0==0 and zero(n*REL['r_K1']-lift(f.REL['n*K1']),one); random.seed(3)
    for S,fn in ((True,'system_S.txt'),(False,'system_U.txt')):
        v,env,rho=values(S); VN,CN=readc(fn); vv=[v[i] for i in VN]; cv=fmpq_mpoly_ctx.get(VN,Ordering.degrevlex); gv=dict(zip(VN,cv.gens())); gv.setdefault('rho',cv.constant(1)); cnt=[0,0]; bad=[]; rej=0
        ev=lambda d:sum((mono(m_)*c_ for m_,c_ in d.items()),0*one)
        def mono(m_):
            t_=one
            for j_,e_ in m_: t_=t_*vv[j_]**e_
            return t_
        for nm,d in CN:
            text,pr=tab[('U',nm)] if not S and ('U',nm) in tab else tab[('S',nm)]
            tp=eval(text,{'__builtins__':{}},gv); fp=cv.from_dict({tuple(dict(m_).get(j,0) for j in range(len(VN))):c_ for m_,c_ in d.items() if c_}); same=tp==fp or tp==-fp       # the text is the line of the file
            E=ev(d); cb=0*one if pr=='def' else eval(pr,{'__builtins__':{}},env)
            if pr!='def': e0=dict(env); e0.update({i:0*one for i in REL}); e0['NA']=e0['j']=0*one; same&=eval(pr,{'__builtins__':{}},e0)==0       # the combination vanishes when all relations hold
            good=same and (zero(E-cb,rho) or zero(E+cb,rho)); cnt[pr!='def']+=good
            if not good: bad.append(nm)
            d2=dict(d); k_=random.choice(list(d2)); d2[k_]+=random.choice((-1,1)); rej+=not zero(ev(d2)-cb,rho) and not zero(ev(d2)+cb,rho)
        allok&=not bad and rej==len(CN); print(fn,'lines',len(CN),'variables',len(VN),': definitions',cnt[0],', consequences',cnt[1],', failures',bad,', changed lines rejected',rej)
    print('RESULT all 99 + 94 lines proved over Q, all changed lines rejected:',allok)
