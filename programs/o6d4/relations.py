"""Rank one, exact over Q.  (1) The 18 basic relations are polynomial combinations of the 19 residuals of program A.  Multipliers are looked for modulo a prime and read as rational numbers; then the identity is
CHECKED over Q, and only this step is the proof.  They are written to relations.txt.  False statements must not be found.  (2) The identities used in the bounds by hand.  (3) The group of sign changes."""
import itertools,os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import fields; from fields import *; from flint import nmod_mat
PR=2**61-1; six=[n,a,b,g,h,k]; ix_=[N.index(i) for i in 'nabghk']; base,_=residuals(); assert len(base)==19
def md(v): return {tuple(int(i) for i in e):int(cf.p)*pow(int(cf.q),-1,PR)%PR for e,cf in v.terms()}
def rat(v):
    for d_ in range(1,65):
        u_=v*d_%PR; u_=u_-PR if u_>PR//2 else u_
        if abs(u_)<10**6: return fmpq(u_,d_)
    raise ValueError
def solve(target,gens,deg):
    cand=[(nm,e,G_) for nm,G_ in gens for e in itertools.product(range(deg+1),repeat=6) if sum(e)<=deg]; cols=[]; t0=md(target); mg={nm:md(G_) for nm,G_ in gens}
    for nm,e,G_ in cand:
        d_={}
        for mm_,cf in mg[nm].items():
            l_=list(mm_)
            for i_,q_ in zip(ix_,e): l_[i_]+=q_
            d_[tuple(l_)]=cf
        cols.append(d_)
    seen=set(t0); used=[False]*len(cols); grow=True
    while grow:
        grow=False
        for i_,d_ in enumerate(cols):
            if not used[i_] and not seen.isdisjoint(d_): used[i_]=True; seen.update(d_); grow=True
    J_=[i_ for i_ in range(len(cols)) if used[i_]]; ri={mm_:i_ for i_,mm_ in enumerate(seen)}; M=nmod_mat(len(seen),len(J_)+1,PR)
    for j_,i_ in enumerate(J_):
        for mm_,cf in cols[i_].items(): M[ri[mm_],j_]=cf
    for mm_,cf in t0.items(): M[ri[mm_],len(J_)]=cf
    R_,rk=M.rref(); out_=[]; j_=0
    for i_ in range(rk):
        while int(R_[i_,j_])==0: j_+=1
        if j_==len(J_): return None
        v_=int(R_[i_,len(J_)])
        if v_: out_.append((cand[J_[j_]],rat(v_)))
    tot=0*one                                                  # the proof: exact identity over Q
    for (nm,e,G_),cf in out_:
        mu=one*cf
        for l_,q_ in zip(six,e): mu*=l_**q_
        tot+=mu*G_
    assert tot==target,'exact check failed'
    return out_
lines=[]; gens=list(base.items()); F8=dict(zip('x y z p F c q w'.split(),(x,y,z,p,F,c,q,w)))
def do(nm,t_,gens):
    for deg in (0,1,2,3):
        sol=solve(t_,gens,deg)
        if sol is None: continue
        d_={}
        for (g_,e,_),cf in sol: d_.setdefault(g_,[]).append(('+' if cf>0 else '')+str(cf)+''.join('*'+l_+('^%d'%q_ if q_>1 else '') for l_,q_ in zip('nabghk',e) if q_))
        lines.append('%s = %s'%(nm,'  +  '.join('(%s)*%s'%(' '.join(v_),str(g_).replace(' ','')) for g_,v_ in d_.items()))); print('%-6s multipliers of degree %d in (n,a,b,g,h,k), %d terms, exact over Q'%(nm,deg,len(sol))); return True
    print(nm,'NOT FOUND'); return False
ok=do('n*x*R1',n*x*R1,gens); gens+=[(l_+'*R1',R1*v_) for l_,v_ in F8.items()]
ok&=do('z*E12',z*E12,gens); gens+=[(l_+'*E12',E12*v_) for l_,v_ in F8.items()]
for nm,t_ in REL.items(): ok&=do(nm,t_,gens)
false=[nm for nm,t_ in (('T',T),('x*x',x*x),('p*F',p*F),('VI with 7L',REL['VI']+L)) if solve(t_,gens,1) is not None]; print('false statements found (must be none):',false); ok&=not false
if ok: open(HERE+'/relations.txt','w').write('\n'.join(lines)+'\n')
# (2) identities behind the bounds; rX = REL[X]
R=dict(REL); res=[]
def chk(nm,E): res.append(E==0); print('  %-6s %s'%('ok' if E==0 else 'FAILED',nm))
A=40*L-2*(n*NN-2*u)-2*T-Th-Q1; ta=n*a*y; Pd=Pi-c*c-q*q-w*w; RIv=(1+s)*(a*R['Z4']+b*R['Z5']+c*R1+R['Tq'])-s*R['III']
SOS=f2*(1+s)*(1-h)**2+(p+F*g)**2+(O*x-a*c)**2+(O*y-r)**2+(O*z-b*q)**2+W+c*c+(1+a*a)*q*q
chk('2u-2L-T = F^2(1+s)(1-h)^2+(p+Fg)^2+((1-sg)x-ac)^2+((1-sg)y-r)^2+((1-sg)z-bq)^2+W+c^2+(1+a^2)q^2',2*u-2*L-T-SOS+R['Cor']+R['VI'])
chk('T q = nz(8L-T)',T*q-n*z*(8*L-T)-(q*R['Tn']+n*z*R['Tq'])); chk('(1+s)(T+Th+q^2+c^2)+14Ls+sP+b^2w^2 = 8L(1+s)',(1+s)*(T+Th+q*q+c*c)+14*L*s+s*P+b*b*w*w-8*L*(1+s)-RIv)
chk('Pd = Pi-c^2-q^2-w^2 = 6L+T+Th+P',Pd-6*L-T-Th-P-(R['III']-a*R['Z4']-b*R['Z5']-c*R1-R['Tq'])); chk('x^2D = 2u+12L-t1^2-2t1 eta+Th2+a^2Pd',x*x*D-2*u-12*L+Th1+2*t1*ta-Th2-a*a*Pd-(R['E11']-a*R['Z4']))
chk('z^2D = 2u+24L-2T-(1+s)q^2-Th2',z*z*D-2*u-24*L+2*T+(1+s)*q*q+Th2-R['E22']); chk('y^2D = 4L-Q3-Th2+2t1 eta-a^2Pd',y*y*D-4*L+Q3+Th2-2*t1*ta+a*a*Pd-(R['Q3']+y*E12+a*R['Z4']))
chk('eta^2 z^2D = Th2 y^2D',ta*ta*z*z*D-Th2*y*y*D); chk('N(D-2n) = 40L-2V-2T-Th-Q1',NN*(D-2*n)-A-(R['E11']+R['E22']+y*E12+R['Q3'])); chk('n(n-1)N+V = 6L-T-Th-P',n*(n-1)*NN+(n*NN-2*u)-6*L+T+Th+P-R['VI'])
chk('F^2((1-h^2)(1+s)-k^2) = 14L+W',f2*((1-h*h)*(1+s)-k*k)-14*L-W-R['III']); chk('nu p^2 = F^2g^2+W+10L',nu*p*p-f2*g*g-W-10*L-R['II'])
# (3) sign changes of the letters that keep all residuals up to a sign
Ls='x y z n p a b F g h k c q w'.split(); iy=[N.index(v) for v in Ls]; cons=set()
for v in base.values():
    m0=None
    for e_,cf in v.terms(): par=sum((int(e_[i])&1)<<j for j,i in enumerate(iy)); m0=par if m0 is None else m0; cons.add(par^m0)
good=[g_ for g_ in range(1<<14) if all(bin(g_&c_).count('1')%2==0 for c_ in cons)]; act=lambda g_,l_:1-2*(g_>>Ls.index(l_)&1); keep=all(act(g_,'n')*act(g_,'x')*act(g_,'z')==1 for g_ in good)
pats={(act(g_,'n'),act(g_,'x'),act(g_,'z'),act(g_,'a')) for g_ in good}; need={(i,j,i*j,l) for i in(1,-1) for j in(1,-1) for l in(1,-1)}; sgn=keep and need<=pats
print('  sign group of order',len(good),', keeps the sign of nxz:',keep,'; with nxz > 0 all signs of n, x, a can be made positive:',need<=pats)
print('RESULT 18 relations proved over Q:',ok,'| identities of the bounds:',all(res),'| signs:',sgn)
