# EXACT (integers; three primes and a size bound).  The potential of maximal D = 5 supergravity on the sector [SL(2)/SO(2)]^4 x R^2 for torus-invariant embedding tensors.
#   Z_A(y) = sum y_i k_0 P_0i                (gauge algebra so(p,q), Y = diag(y1,y1,y2,y2,y3,y3))
#   Z_B(z) = sum z_i (R_0i + R_lm)            (gauge algebra su(3,1))
import sys,itertools,time; t0=time.time(); import numpy as np
from e6 import d,ia,ib,act
dl=np.rint(d*np.sqrt(10)).astype(np.int64); assert np.abs(d*np.sqrt(10)-dl).max()<1e-12 and set(np.unique(dl))=={-1,0,1}
# d = dl/sqrt(10) exactly: the entries are sqrt(18/5)/6 and sqrt(9/10)/3, whose squares are 1/10
def ine6(t): return not (np.einsum('ma,abc->mbc',t,dl)+np.einsum('nb,abc->anc',t,dl)+np.einsum('pc,abc->abp',t,dl)).any()
tri=[(0,1,2),(0,3,4),(1,3,5),(2,4,5)]
def gen(T):
    Tc=tuple(i for i in range(6) if i not in T)
    for sg in (1,-1):
        t=np.zeros((27,27),np.int64); h=np.zeros((27,27),np.int64)
        for S,al,s0,w in ((T,0,1,1),(Tc,1,sg,-1)):
            for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
                i,j=S[a],S[b]; s=s0
                if i>j: i,j=j,i; s=-s
                m,n=ia[i,j],ib(S[c],al); t[m,n]=t[n,m]=s; h[m,m]=w; h[n,n]=-w
        for q in (t,): 
            if ine6(t) and ine6(h): return t,h
    raise SystemExit('no generator')
TH=[gen(T) for T in tri]; ts=[a for a,_ in TH]; ks=[h@t for t,h in TH]; I27=np.eye(27,dtype=np.int64)
ok=all(ine6(k) for k in ks) and all((k==-k.T).all() for k in ks) and all((t@t@t==t).all() and np.trace(t@t)==12 for t in ts)
ok&=all((a@b==b@a).all() for a,b in itertools.product(ts+ [] ,ts)) and all((a@b==b@a).all() for a,b in itertools.product(ks,ks)) and all((ts[r]@ks[s]==ks[s]@ts[r]).all() for r in range(4) for s in range(4) if r!=s)
print('four commuting sl(2) (t_r, h_r, k_r) in e6, integer matrices, t^3 = t, tr t^2 = 12:',ok)
P={(r,s):(ts[r]@ts[r])@(ts[s]@ts[s]) for r,s in itertools.combinations(range(4),2)}
R=lambda r,s,e:(ks[r]+e*ks[s])@P[r,s]          # twice the rotation generator of one weight plane
J=np.nonzero(dl); M,p_,r_=J; pairs=[(i,j) for i in range(len(M)) for j in range(len(M)) if M[i]==M[j]]; a=np.array(pairs)
Pi,Ri,Si,Qi=p_[a[:,0]],r_[a[:,0]],p_[a[:,1]],r_[a[:,1]]; sg=dl[M[a[:,0]],Pi,Ri]*dl[M[a[:,1]],Si,Qi]      # sum_M dl_MPR dl_MSQ Z^PQ Z^SR
df=dl.astype(float)      # float64 with small integers is exact (all numbers below 2^53)
def kap(Z): u=np.tensordot(df,Z.astype(float),([1],[0])).transpose(0,2,1); v=u.reshape(27,729)@u.transpose(0,2,1).reshape(27,729).T; return np.rint(v).astype(np.int64)   # u[M,Q,R]=dl_MPR Z^PQ
def QC(Z):    # Z^{MN} X_N = 0, X_{MN}^P sqrt(10) = dl_MNQ Z^PQ + dl_MQS dl_NRT dl^PQR Z^ST
    zf=Z.astype(float); t=np.tensordot(zf,df,([1],[2])); v=np.tensordot(t,df,([2],[2])); x=np.tensordot(df,zf,([2],[1]))+np.tensordot(df,v,([2,1],[0,3])); return not np.rint(np.tensordot(zf,x,([1],[0]))).any()
ZA=[ks[0]@P[0,i] for i in (1,2,3)]
def candB():
    prs=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
    for e in itertools.product((1,-1),repeat=6):
        for o in itertools.product((1,-1),repeat=3):
            Zs=[R(*prs[i][0],e[2*i])+o[i]*R(*prs[i][1],e[2*i+1]) for i in range(3)]; Z=Zs[0]+2*Zs[1]+3*Zs[2]; K=kap(Z)
            if (K@Z).any() or np.trace(K)+(Z*Z).sum()!=0: continue
            if QC(Z): return e,o,Zs
    return None
t1=time.time(); e,o,ZB=candB(); print('seconds so far %.2f'%(time.time()-t0)); print('su(3,1) tensor: plane signs',e,'relative signs',o)
def sig(Z): w=np.linalg.eigvalsh(kap(Z).astype(float)); return int((w>1e-6).sum()),int((w<-1e-6).sum())
for n,Zs,cs in (('A',ZA,((1,2,3),(1,2,-3),(-1,5,2))),('B',ZB,((1,2,3),(1,2,-3),(-1,5,2)))):
    for c in cs: Z=sum(a_*z for a_,z in zip(c,Zs)); print(n,c,'quadratic constraint',QC(Z),'signature (non-compact, compact) of the Killing form',sig(Z))
PR=[268435399,268435367,268435361]
def V2(Z,q=None):  # 2V = |Z|^2 + sum_M tr(dl_M Z dl_M Z)
    s=(Z*Z)%q; t=(Z[Pi,Qi]*Z[Si,Ri])%q; return (int(s.sum())+int((sg*t).sum()))%q
def V2x(Zc,w):     # 2 V(e^{x.t} Z) with e^{x_r} = w_r, multiplied by prod (2 w_r)^4, exact
    res=[]
    for q in PR:
        E=I27
        for t,ww in zip(ts,w): E=(E@(2*ww*I27+(ww*ww-1)*t+(ww-1)**2*(t@t)))%q
        Zq=(E@((Zc%q)@E.T%q))%q; res.append(V2(Zq,q))
    m=1; x=0
    for q,r in zip(PR,res): x+=m*((r-x)*pow(m,-1,q)%q); m*=q
    return x if x<m//2 else x-m
from fractions import Fraction as Fr
LIMIT=float(sys.argv[1]) if len(sys.argv)>1 else 0
def FA(y,c): return 2*(4*sum(y[i]**2*(c[i+1]**2-1) for i in range(3))-8*sum(y[i]*y[j]*c[i+1]*c[j+1] for i,j in ((0,1),(0,2),(1,2))))
def FB(z,c,s=(1,1,1)):  # 16 x [ 1/2 sum(c_r^2-1)|z|^2 + 2 sum_k s_k (c_0 c_k - c_l c_m) z_l z_m ] with signs s_k
    return 16*(Fr(1,2)*sum(a*a-1 for a in c)*sum(a*a for a in z)+2*sum(s[k]*(c[0]*c[k+1]-c[l+1]*c[m+1])*z[l]*z[m] for k,l,m in ((0,1,2),(1,0,2),(2,0,1))))
nodes=list(itertools.product((1,2,3),repeat=4)); zs=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]; ch=lambda w:[(Fr(a*a)+Fr(1,a*a))/2 for a in w]
def test(Zs,F,nodes=nodes):
    for w in nodes:
        if LIMIT and time.time()-t0>LIMIT: raise SystemExit('stopped by the time guard')
        for c in zs:
            v=Fr(V2x(sum(a_*z for a_,z in zip(c,Zs)),w),int(np.prod([2*a_ for a_ in w]))**4)
            if v!=F(c,ch(w)): return False,(w,c,v,F(c,ch(w)))
    return True,None
print('2V = formula A at all',len(nodes),'nodes x 6:',test(ZA,FA))
sB=[s for s in itertools.product((1,-1),repeat=3) if test(ZB,lambda z,c:FB(z,c,s),[(2,1,1,1),(1,2,1,1),(1,1,2,3),(3,2,1,2)])[0]]; print('signs in formula B',sB)
print('2V = formula B at all nodes:',test(ZB,lambda z,c:FB(z,c,sB[0])) if sB else 'NO SIGNS FIT')
print('control (a changed coefficient in A must fail):',test(ZA,lambda y,c:FA(y,c)+2*sum(y[i]*y[j]*c[i+1]*c[j+1] for i,j in ((0,1),(0,2),(1,2))))[0]); print('seconds %.2f'%(time.time()-t0))
