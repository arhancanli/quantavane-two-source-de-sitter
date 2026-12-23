"""Rank two, F6 = 0, floating point (decides nothing): Levenberg-Marquardt from random starts inside the hand bounds for T > 0.  python3 rank2_search.py signT seconds seed
Frame: e4 = kernel of Q, d = c e4 + s e5, F2(e4,e3) = 0; Lambda = 1.  The equations are those of program A with the structure constants as letters, the relations of the algebra, and combinations of them.
signT = -1 is the control: the second charge is then positive, which is not allowed here, but the equations have solutions."""
import os,sys,time; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,os.path.dirname(HERE)]
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
import equations_a as EA, numpy as np
from flint import fmpq_mpoly_ctx, Ordering, fmpq
T_=lambda A:np.swapaxes(A,-1,-2)
V='c s T t F h0 de b0 be X25 X26 X35 X36 n2 n3 x y M25 M26 M35 M36 p u v w5 w6 a b g K22 K23 K32 k2 k3 m5 m6 Y25 Y26 Y35 Y36 O5 O6 e5 e6 l n'.split()
ctx=fmpq_mpoly_ctx.get(V,Ordering.degrevlex); G=dict(zip(V,ctx.gens())); globals().update(G); one=ctx.constant(1); half=one*fmpq(1,2); q0=0*one
f={(2,4,5):n2,(3,4,5):n3,(2,4,6):x,(3,4,6):y,(1,5,6):p,(2,5,6):u,(3,5,6):v,(4,2,5):M25,(4,2,6):M26,(4,3,5):M35,(4,3,6):M36,
 (5,1,5):b,(6,1,5):-a,(4,1,5):-w5,(5,1,6):g,(6,1,6):-b,(4,1,6):-w6,(2,1,2):K22,(3,1,2):K23,(2,1,3):K32,(3,1,3):-K22}
def star(W):
    R={}
    for k,q in W.items():
        co=tuple(i for i in range(1,7) if i not in k); sg,_=EA.srt(k+co); R[co]=sg*q
    return R
F2={(1,4):F*b0,(2,4):F*be,(1,5):c*m6,(1,6):-c*m5,(2,5):F*X25,(2,6):F*X26,(3,5):F*X35,(3,6):F*X36}
H={(4,5,6):h0,(1,2,4):k2,(1,3,4):k3,(2,3,5):m5,(2,3,6):m6,(1,2,5):Y25,(1,2,6):Y26,(1,3,5):Y35,(1,3,6):Y36}
Om={(1,5):O5,(1,6):O6,(2,5):-c*M25,(2,6):-c*M26,(3,5):-c*M35,(3,6):-c*M36}
src=[(6,{(i,i):one for i in (1,2,3)},'s',t),(4,{(4,4):c*c,(4,5):c*s,(5,5):s*s},'s',-T)]
RES=EA.residuals(6,4,f,one,H,{0:{():F},2:F2,4:star(Om),6:{}},src,half)
RES[('BI',4,5,6)]+=t; RES[('BI',1,2,3,5,6)]+=-c*T; RES[('BI',1,2,3,4,6)]+=s*T   # sign (s1,s2,s4)=(1,-1,1), fixed by identities.py
XX=X25**2+X26**2+X35**2+X36**2; NN=n2**2+n3**2+x**2+y**2; MM=M25**2+M26**2+M35**2+M36**2; YY=Y25**2+Y26**2+Y35**2+Y36**2; OO=O5**2+O6**2; mm=m5**2+m6**2; kk=k2**2+k3**2; ww=w5**2+w6**2; uu=u**2+v**2
cof=M36*X25-M35*X26-M26*X35+M25*X36; B5=F*(X35*k2-X25*k3-b0*m5+be*Y35); B6=F*(X36*k2-X26*k3-b0*m6+be*Y36)
ALG={'cs':c*c+s*s-1,'S55':n2*M25+n3*M35-p*a,'S56':n2*M26+n3*M36-p*b,'S65':x*M25+y*M35-p*b,'S66':x*M26+y*M36-p*g,'w5':u*M25+v*M35-p*w5,'w6':u*M26+v*M36-p*w6,
 # p K = M eps N, eps_65=1, eps_56=-1:  p K_ab = M_a6 N_5b - M_a5 N_6b
 'K22':M26*n2-M25*x-p*K22,'K23':M26*n3-M25*y-p*K23,'K32':M36*n2-M35*x-p*K32,'K33':M36*n3-M35*y+p*K22,
 'NK52':n2*K22+n3*K32-b*n2+a*x,'NK53':n2*K23-n3*K22-b*n3+a*y,'NK62':x*K22+y*K32-g*n2+b*x,'NK63':x*K23-y*K22-g*n3+b*y,
 # K M = M eps R:  (K M)_aj = M_a6 R_5j - M_a5 R_6j
 'KM25':K22*M25+K23*M35-M26*a+M25*b,'KM26':K22*M26+K23*M36-M26*b+M25*g,'KM35':K32*M25-K22*M35-M36*a+M35*b,'KM36':K32*M26-K22*M36-M36*b+M35*g,
 'detK':K22**2+K23*K32+a*g-b*b}
DEF={'m5':m5-be*M35,'m6':m6-be*M36,'k2':k2+K22*be,'k3':k3+K32*be,'e5':e5-a*l+b*n,'e6':e6-b*l+g*n,'O5':O5-c*w5-e5,'O6':O6-c*w6-e6,'n':s*T*(s-n)-4,'de':de-F+h0,'dt':de*t-18*F}
def core():
    D={}
    for k,q in RES.items():
        if isinstance(q,int) or q==0 or k[0] in('J','tr','dH','eC'): continue
        if k[0]=='E' or k[0] in ('L1','L2'): continue
        if k in (('eH',1,5),('eH',1,6)): continue
        q=q*2
        if k[0]=='BI' and len(k)<=4 and k!=('BI',4,5,6):
            q=ctx.from_dict({tuple(int(o)-(i==V.index('F')) for i,o in enumerate(e)):cf for e,cf in q.terms()})   # divided by F
        D[''.join(str(o) for o in k)]=q
    return D
R=lambda i,j: RES[('E',i,j)]
LR={'t':t-4-T-F*F*(1+b0*b0+be*be+XX)-c*c*mm-OO-c*c*MM,'tr':F*F-6-T-h0*h0-kk-mm-YY-OO-c*c*MM,
 'E12':R(1,2)*2,'E13':R(1,3)*2,'E23':R(2,3)*2,'E45':R(4,5)*2,'E46':R(4,6)*2,'E56':R(5,6)*2,'E2m3':(R(2,2)-R(3,3))*2,'E5m6':(R(5,5)-R(6,6))*2}
RD=F*F*(1+b0*b0+be*be+XX)+c*c*mm+OO+c*c*MM   # S
IDN={'ii':p*p-2-T-ww-4*b*b-(a-g)**2-4*K22**2-(K23+K32)**2-F*F*b0*b0-c*c*mm-kk-YY-c*c*MM,
 'iii':NN+uu-4-2*T-(1+c*c)*MM-F*F*(be*be+XX)-kk-2*mm-YY-2*OO,
 'i':NN-MM-ww-2-c*c*T-F*F*(1+XX)-c*c*mm+h0*h0+kk,
 'vi':uu+ww+4-s*s*T-F*F*be*be-kk-s*s*mm-OO,
 'trP':p*p+NN+uu+2*p*(a+g)-12-2*T-kk-mm-YY-F*F*(b0*b0+be*be+XX)-c*c*mm-2*OO-2*c*c*MM,
 'BIr':s*s*T-4+e5*O5+e6*O6+n*B6-l*B5,
 'Hb0':F*F*b0*b0-p*h0*b0+c*F*b0*cof+b0*(M25*Y25+M26*Y26+M35*Y35+M36*Y36),
 'Hbe':F*F*be*be+F*be*(X36*O5-X35*O6)-h0*u*be+kk+s*s*mm+be*(Y25*w5+Y26*w6),
 'nu':t-F*h0-F*(p*b0+u*be-x*X25-y*X35+n2*X26+n3*X36)}
def allsys():
    D={}; D.update(ALG); D.update(DEF); D.update(LR); D.update(core()); D.update(IDN); return D
D=allsys(); VI={v:i for i,v in enumerate(V)}; use=[k for k in D if k not in ALG and k not in DEF and k not in ('t',)]   # 'ii','trP' (E11, E55+E66) are needed: without them the system is two equations short
def src(q):
    ts=[]
    for e,cf in q.terms():
        s=repr(float(cf.p)/float(cf.q))
        for i,o in enumerate(e):
            for _ in range(int(o)): s+='*%s'%V[i]
        ts.append(s)
    return '+'.join(ts)
code=compile('['+','.join(src(D[k]) for k in use)+']','x','eval')
sT=float(sys.argv[1]) if len(sys.argv)>1 else 1.
def letters(q):
    th,D_,F,b0,be,X25,X26,X35,X36,n2,n3,x,y,A,B,C,p,u,v,l=q.T
    c=np.cos(th);s=np.sin(th);T=sT*D_*D_; det=n2*y-n3*x
    M25=(y*A-n3*B)/det;M35=(-x*A+n2*B)/det;M26=(y*B-n3*C)/det;M36=(-x*B+n2*C)/det
    a,b,g=A/p,B/p,C/p; w5=(u*M25+v*M35)/p; w6=(u*M26+v*M36)/p
    K22=(M26*n2-M25*x)/p;K23=(M26*n3-M25*y)/p;K32=(M36*n2-M35*x)/p
    m5=be*M35;m6=be*M36;k2=-K22*be;k3=-K32*be; n=s-4/(T*s); e5=a*l-b*n;e6=b*l-g*n;O5=c*w5+e5;O6=c*w6+e6
    Y25=b0*M25+be*w5-X25*b+X26*a-K22*X25-K23*X35; Y26=b0*M26+be*w6-X25*g+X26*b-K22*X26-K23*X36
    Y35=b0*M35-X35*b+X36*a-K32*X25+K22*X35; Y36=b0*M36-X35*g+X36*b-K32*X26+K22*X36
    t=4+T+F*F*(1+b0**2+be**2+X25**2+X26**2+X35**2+X36**2)+c*c*(m5**2+m6**2)+O5**2+O6**2+c*c*(M25**2+M26**2+M35**2+M36**2)
    de=18*F/t;h0=F-de; loc=locals(); return {k:loc[k] for k in V}
def res(q,*a):
    L=letters(q); r=eval(code,{},L); o=np.ones(len(q)); return np.stack([z*o for z in r],1)
def jac(q,*a):
    n,m=q.shape; z=np.repeat(q[:,None,:],m,1).astype(complex); z[:,range(m),range(m)]+=1e-20j
    return T_(res(z.reshape(n*m,m),*a).imag.reshape(n,m,-1)/1e-20)
def run(q,a,its=300):
    n,m=q.shape; mu=np.ones(n); r=res(q,*a); c=(r*r).sum(1); c=np.where(np.isfinite(c),c,1e99); act=c<1e90
    for it in range(its):
        i=np.where(act)[0]
        if len(i)==0: break
        A=jac(q[i],*a); ok=np.isfinite(A).all((1,2)); act[i[~ok]]=False; i=i[ok]; A=A[ok]
        if len(i)==0: break
        g=T_(A)@r[i][:,:,None]; H=T_(A)@A; dg=np.einsum('bii->bi',H); todo=np.arange(len(i))
        for _ in range(7):
            y=q[i[todo]]-np.linalg.solve(H[todo]+mu[i[todo]][:,None,None]*np.eye(m)*(1e-3+dg[todo][:,None,:]),g[todo])[:,:,0]
            with np.errstate(all='ignore'): ry=res(y,*a); cy=(ry*ry).sum(1)
            gd=np.where(np.isfinite(cy),cy,1e99)<c[i[todo]]; j=i[todo[gd]]; dc=c[j]-cy[gd]; q[j]=y[gd]; r[j]=ry[gd]; act[j]=~((cy[gd]<1e-21)|((it>100)&(dc<1e-5*c[j]))); c[j]=cy[gd]; mu[j]=np.maximum(mu[j]/7,1e-14); todo=todo[~gd]; mu[i[todo]]*=6
            if len(todo)==0: break
        act[i[todo]]&=mu[i[todo]]<1e8; act&=abs(q).max(1)<1e5
    return q,c
if __name__=='__main__':
    T0=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); t0=time.time(); N=0; Z=[];C=[];nb=40
    while time.time()-t0<T0:
        sc=np.exp(rng.uniform(0.3,2.3,size=(nb,1))); q=rng.normal(size=(nb,20))*sc
        q[:,0]=rng.uniform(.02,np.pi-.02,nb); q[:,1]=np.sqrt(rng.uniform(0,30 if sT>0 else 70,nb)); q[:,2]=rng.uniform(2.4,3+sc[:,0]*2)
        bb=rng.normal(size=(nb,6)); bb*=(np.sqrt(rng.uniform(0,5,nb))/np.linalg.norm(bb,axis=1))[:,None]; q[:,3:9]=bb; q[:,13:16]*=sc*.5; q[:,16]=abs(q[:,16])+1
        with np.errstate(all='ignore'): q,cst=run(q,(),its=200)
        N+=nb; C.append(cst); Z.append(q)
    Z=np.concatenate(Z);C=np.concatenate(C); ok=C<1e-15; print('RESULT sT',sT,'equations',len(use),'starts',N,'zeros',ok.sum(),'cost q0 5 50: %.3g %.3g %.3g'%tuple(np.quantile(C,[0,.05,.5])),'%.0f s'%(time.time()-t0),flush=True)
    i=np.argsort(C)[:400]; L=letters(Z[i]); seen=[]
    for j in range(len(i)):
        key=np.array([L[k][j] for k in('T','t','F')]); key[2]=abs(key[2]); 
        if any(abs(key-z).max()<1e-3*(1+abs(key).max()) for z in seen): continue
        seen.append(key)
        if len(seen)<=6: print('  cost %.2e'%C[i[j]],{k:round(float(L[k][j]),3) for k in 'T t F c s p u v n2 n3 x y M25 M26 M35 M36 a b g l b0 be'.split()})
