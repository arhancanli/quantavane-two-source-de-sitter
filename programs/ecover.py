"""One-equation certificates (Theorem M / F of CLAIM_M with coupling) with CONSTANT parameters on boxes; X = 2x; signature (6-q,q).
Parameters: kap (eps = 2 c1 kap, eps q < 6-2q), eta in [0,kap], zeta_u, gam_u >= 0, r_u, beta_u (split in Lemma P), nu_u (split in Lemma N, rank 2 only).
Conditions (Pa)(Pb)(Pz)(Pd)(Na)(Nb)(Nz)(Nd)(g)(l)(i)(f-)(f+)(r): see CLAIM_COVER.md section E.  They are linear in the parameters (r_u: a cone), so a small conic program proposes them at the centre;
the check on the box is separate: interval arithmetic for every entry (box cut into 3^4 parts), positivity of 3x3 matrices by midpoint - radius.  Nothing degenerates on the face X3 = X4 = 0, so the boxes contain it.
usage: ecover.py test | sample ... (see main)"""
import sys, time, itertools
import numpy as np
T0=time.time(); IN={1:(1,2),2:(0,2),3:(0,1)}
class I:   # interval arrays, outward by a relative 1e-15 per operation
    __slots__=('l','h')
    def __init__(s,l,h): s.l=l; s.h=h
    @staticmethod
    def of(v): return v if isinstance(v,I) else I(v,v)
    @staticmethod
    def o(l,h): return I(l-1e-15*np.abs(l),h+1e-15*np.abs(h))
    def __add__(a,b): b=I.of(b); return I.o(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+(-I.of(b))
    def __rsub__(a,b): return I.of(b)+(-a)
    def __mul__(a,b): b=I.of(b); p=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h); return I.o(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3])),np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3])))
    __rmul__=__mul__
    def sq(a): l=np.where((a.l<=0)&(a.h>=0),0.,np.minimum(a.l*a.l,a.h*a.h)); return I.o(l,np.maximum(a.l*a.l,a.h*a.h))
    def inv(a): assert (a.l>0).all(); return I.o(1/a.h,1/a.l)
    def abs(a): return I(np.where((a.l<=0)&(a.h>=0),0.,np.minimum(np.abs(a.l),np.abs(a.h))),np.maximum(np.abs(a.l),np.abs(a.h)))
class R:   # plain numbers with the same interface
    @staticmethod
    def sq(a): return a*a
def sq(a): return a.sq() if isinstance(a,I) else a*a
def inv(a): return a.inv() if isinstance(a,I) else 1/a
def ab(a): return a.abs() if isinstance(a,I) else abs(a)
def data(c,s,c1,s1,D0=None):
    """c,s: lists for planes 2,3,4 ; X-dependent quantities shared by all conditions"""
    y=sq(s1); d={}; d['y']=y; P=c[0]*c[1]*c[2]; pi=s[0]*s[1]*s[2]; Sp=sq(s[0])+sq(s[1])+sq(s[2]); d.update(P=P,pi=pi,Sp=Sp)
    return d
def conds(c1,s1,c,s,q,p,dif):
    """p = dict of parameters (numbers or affine expressions); returns list of (kind, data) : ('s', expr >= 0) , ('m3', diag list, off list) , ('m2', a,b,c), ('r', r, a, b).
    dif = (c1 - c_u, X-functions with less cancellation): dc[u] = c1-c_u, chm[u] = cosh(X1-X_u), chp[u]=cosh(X1+X_u), shm, shp"""
    dc,chm,chp,shm,shp,phi1=dif; y=s1*s1 if not isinstance(s1,I) else s1.sq(); P=c[0]*c[1]*c[2]; pi=s[0]*s[1]*s[2]; s2_=[sq(v) for v in s]; Sp=s2_[0]+s2_[1]+s2_[2]; is1=inv(s1); k,eta=p['kap'],p['eta']; out=[]
    coth=c1*is1; bh=1+(c1*k)*2; A=[]; B=[]; psi=(c1*c1 if not isinstance(c1,I) else c1.sq())*is1+bh*s1
    for u in range(3):
        i,j=IN[u+1]; cc,ss=c[i]*c[j],s[i]*s[j]; g=s2_[i]+s2_[j]; rho=s[u]*is1; be=p['beta'][u]
        rp=ss+rho*g*.5; out+=[('s',cc-(rp-be)),('s',cc+(rp-be))]; yu=shm[u]*shp[u]         # y - s_u^2 = sinh(X1-X_u) sinh(X1+X_u)
        a=p['a'][u]; m=ss*(yu+2)+be*2-rho*2; out+=[('s',cc*yu-m-a),('s',cc*yu+m-a)]; b=p['b'][u]; tc=2*sq(c1)+bh*(y+s2_[u])
        if q==1: m=ss*tc; out+=[('s',cc*tc+cc*bh*2-m-b),('s',cc*tc+cc*bh*2+m-b)]
        else: nu=p['nu'][u]; m=ss*tc-s[u]*psi*2+nu*2; w=cc*dc[u]*(c1*2+bh*dc[u]); out+=[('s',w-m-b),('s',w+m-b)]
        out.append(('r',p['r'][u],a,b))
    out.append(('m3',[1-pi*is1]*3,[-p['beta'][u] for u in range(3)],1.)); out.append(('m3',[phi1]*3,[2*(p['beta'][u]-s[u]*is1*(1+(s2_[IN[u+1][0]]+s2_[IN[u+1][1]])*.5)) for u in range(3)],1.))
    if q==2:
        b1=1+bh; H=b1*(c1*P)-bh-psi*pi; out.append(('m3',[H]*3,[-p['nu'][u] for u in range(3)],1.)); Z=c1*(c1-P)*2+bh*(sq(c1-P)-(P*P if not isinstance(P,I) else P.sq())+1+Sp)-psi*pi*2; of=[]
        for u in range(3):
            i,j=IN[u+1]; cc,ss=c[i]*c[j],s[i]*s[j]; g=s2_[i]+s2_[j]; h=cc*(b1*(c1*c[u])-bh); xi=s[u]*psi*g*.5-bh*ss-p['nu'][u]; out+=[('s',h-xi),('s',h+xi)]; of.append(2*(p['nu'][u]-s[u]*psi*(1+g*.5)))
        out.append(('m3',[Z]*3,of,1.))
    chi=coth+s1*k; out+=[('s',eta+chi*pi),('s',k-eta),('s',eta*1.)]; off=[]; EE=[]; kc=1+c1*k
    dg=(c1-P)+k*(1+(y+Sp)*.5-c1*P)+eta; G=c1+P+k*(1+(y+Sp)*.5+c1*P)+eta
    for u in range(3):
        i,j=IN[u+1]; cc,ss=c[i]*c[j],s[i]*s[j]; g=s2_[i]+s2_[j]; mu=s[u]*g*chi; ze,ga,r=p['zeta'][u],p['gam'][u],p['r'][u]
        out+=[('s',ze-mu),('s',ze+mu),('s',(cc-ss)*k*4-ze+mu),('s',(cc+ss)*k*4-ze-mu)]
        q2=ss*(2*c1+(y+s2_[u])*k); out+=[('s',ga+q2),('s',ga-q2),('s',4*(shp[u]*is1+chp[u]*k)-ga-q2),('s',4*(shm[u]*is1+chm[u]*k)-ga+q2)]
        M1=cc*(2*c1+(2+y+s2_[u])*k)-r*(2*inv(c1)); M2=c[u]*(2+g)*kc; off.append((M1+ze-M2-ga)*.5); EE.append(M1+ze+M2+ga)
    out.append(('m3',[dg]*3,off,1.)); w=[(EE[IN[u+1][0]]+EE[IN[u+1][1]]-EE[u])*.5-G for u in range(3)]     # sum w_u F_u^2 >= 0 on F1+F2+F3 = 0
    out.append(('m2',w[0]+w[2],w[1]+w[2],w[2])); return out,bh
def prep(x):
    X1=x[0]; X=x[1:]; return np.cosh(X1),np.sinh(X1),[np.cosh(v) for v in X],[np.sinh(v) for v in X],([2*np.sinh((X1+v)/2)*np.sinh((X1-v)/2) for v in X],[np.cosh(X1-v) for v in X],[np.cosh(X1+v) for v in X],[np.sinh(X1-v) for v in X],[np.sinh(X1+v) for v in X],np.sinh(X1)**2-sum(np.sinh(v)**2 for v in X)-2*np.prod(np.sinh(X))/np.sinh(X1))
class Prop:
    k=0
    def __init__(S,q):
        import cvxpy as cp; S.cp=cp; S.q=q; v=lambda n=3:[cp.Variable() for _ in range(n)]; S.t=cp.Variable(); S.p=dict(kap=cp.Variable(nonneg=True),eta=cp.Variable(nonneg=True),beta=v(),nu=v(),a=v(),b=v(),r=v(),zeta=v(),gam=v())
    def solve(S,x,ray=False,soft=False):
        """soft=True: other margins, smaller for the matrix of (f-), whose entries are constants of the box, larger for (l), (i) (better proposals near the face far out).  ray=True: beta_u = rho_u(1+g_u/2), nu_u = s_u psi(1+g_u/2), r_2 = 0; then (Pb)(Pz)(Pd)(Nb)(Nz)(Nd) hold in the whole chamber and (Pa),(Na) near the ray by the estimate `rayPN`"""
        cp=S.cp; c1,s1,c,s,dif=prep(x); V_=S.p
        if ray:
            f_=[1+(s[IN[u+1][0]]**2+s[IN[u+1][1]]**2)/2 for u in range(3)]; V_=dict(S.p); V_['beta']=[s[u]/s1*f_[u] for u in range(3)]; ps_=(c1*c1+(1+2*c1*V_['kap'])*s1*s1)/s1; V_['nu']=[ps_*(s[u]*f_[u]) for u in range(3)]; V_['r']=[0.*V_['r'][0]]+V_['r'][1:]
        L,bh=conds(c1,s1,c,s,S.q,V_,dif); t=S.t; km=(4. if S.q==1 else 1.)/(2*c1); P=c[0]*c[1]*c[2]; dg=max(c1-P,2e-3*c1); q=S.q; con=[t<=1,(bh-1)*q<=(6-2*q)*(1-.15*t)]; n3=0; ns=0; per=6
        yu=[a*b for a,b in zip(dif[3],dif[4])]; m3=[.2,.5*max(dif[5],1e-9)]+([.14*c1*P,.2*dg] if q==2 else [])+[(.02 if soft else .3)*dg]
        for z in L:
            if z[0]=='s':
                if ns<3*per:
                    u,l=divmod(ns,per)
                    if not (ray and (u==0 or l<2)): con.append(z[1]>=(t*.2 if l<2 else 0))
                elif ns<3*per+(6 if q==2 else 0):
                    if not ray: con.append(z[1]>=t*.05*c1)
                else:
                    m=ns-3*per-(6 if q==2 else 0); u_,l_=divmod(m-3,8); con.append(z[1]>=t*((.2*km if m<3 or l_<4 else .3) if not soft else .2*km if m<3 else .5*km*c[IN[u_+1][0]]*c[IN[u_+1][1]] if l_<4 else .6*(.5*km*dif[1][u_]+dif[3][u_]/s1)))
                ns+=1
            elif z[0]=='r': i,j=IN[S.k+1]; w=.1*c[i]*c[j]*c1*np.sqrt(max(yu[S.k],0)*(1 if q==1 else dif[0][S.k]/c1)); S.k=(S.k+1)%3; con+=[] if ray and S.k==1 else [cp.quad_over_lin(2*z[1]+t*w,z[2])<=z[3],z[2]>=0,z[3]>=0,z[1]>=0]
            elif z[0]=='m3' and ray and n3<len(m3)-1: n3+=1
            elif z[0]=='m3': d,o=z[1],z[2]; con.append(cp.bmat([[d[0],o[2],o[1]],[o[2],d[1],o[0]],[o[1],o[0],d[2]]])-m3[n3]*t*np.eye(3)>>0); n3+=1
            else: con.append(cp.bmat([[z[1],z[3]],[z[3],z[2]]])-.3*t*np.eye(2)>>0)
        pr=cp.Problem(cp.Maximize(t),con)
        try: pr.solve(solver='CLARABEL')
        except Exception: return None,-1
        if S.t.value is None or not np.isfinite(S.t.value): return None,-1
        f=lambda v:float(v.value) if v.value is not None else 0.
        return {k:([f(z) for z in v] if isinstance(v,list) else f(v)) for k,v in S.p.items()},float(S.t.value)
def pos3(d,o):   # interval 3x3: midpoint eigenvalue > radius (row sum)
    n=max(len(v.l) for v in d+o); M=np.zeros((n,3,3)); E=M.copy()
    for (i,j),v in (((0,0),d[0]),((1,1),d[1]),((2,2),d[2]),((1,2),o[0]),((0,2),o[1]),((0,1),o[2])): v=I(np.broadcast_to(v.l,M.shape[:1]),np.broadcast_to(v.h,M.shape[:1])); M[:,i,j]=M[:,j,i]=(v.l+v.h)/2; E[:,i,j]=E[:,j,i]=(v.h-v.l)/2
    return np.linalg.eigvalsh(M)[:,0]-E.sum(2).max(1)-1e-12*np.abs(M).max((1,2))
# x-dependent parameters built from constants tP, tN, o, gam, zeta, ck = kap c1, h0 = eta/kap of a box:  beta_u = rho_u(1+g_u/2) + tP_u phi/(2 s1) ; nu_u = s_u psi(1+g_u/2) + tN_u Z/2 ; off-diagonal of (f-) = o_u dg(x) ;
# M1_u - 2 r_u/c1 = m_u := M2_u + gam_u - zeta_u + 2 o_u dg , which defines r_u.  With kc = 1+c1 kap: G = dg + 2 P' kc and M2_u - 2 P' kc = kc c_u (c_s-c_t)^2, so (f+) contains only e_u = kc c_u (c_s-c_t)^2 + gam_u - (1-o_u) dg.
def derive(x,p,q):
    """constants of the box from the solution at the centre, rounded to multiples of 2^-40 (so 1+ck, 1+2ck, gam-zeta, 1-o are exact)"""
    c1,s1,c,s,dif=prep(x); y=s1*s1; k=p['kap']; bh=1+2*c1*k; psi=(c1*c1+bh*y)/s1; P=c[0]*c[1]*c[2]; pi=s[0]*s[1]*s[2]; Sp=sum(v*v for v in s); dg=(c1-P)+k*(1+(y+Sp)*.5-c1*P)+p['eta']; Z=2*c1*(c1-P)+bh*((c1-P)**2-P*P+1+Sp)-2*psi*pi; d=dict(ck=c1*k,h0=p['eta']/k if k>0 else 0.,zeta=p['zeta'],gam=p['gam'],tP=[],tN=[],o=[])
    for u in range(3):
        i,j=IN[u+1]; g=s[i]**2+s[j]**2; f=1+g/2; d['tP'].append(2*(p['beta'][u]-s[u]/s1*f)/dif[5] if dif[5]>1e-12 else 0.); d['tN'].append(2*(p['nu'][u]-s[u]*psi*f)/Z if q==2 and Z>1e-12 else 0.); M1=c[i]*c[j]*(2*c1+(2+y+s[u]**2)*k)-2*p['r'][u]/c1; d['o'].append((M1+p['zeta'][u]-c[u]*(2+g)*(1+k*c1)-p['gam'][u])/2/dg)
    rd=lambda v:float(np.round(v*2.**40)/2.**40)
    return {k:[rd(x) for x in v] if isinstance(v,list) else rd(v) for k,v in d.items()}
def conds2(c1,s1,t1,c,s,t,q,d,dif,ray=False):
    """the conditions of CLAIM_COVER section 4; every entry must be >= 0 (m3: 3x3 matrix >= 0).  Conditions with large numbers are divided by c1, c_sc_t or c1^2 (c_sc_t)^2"""
    dc,df,chm,chp,shm,shp,phi1=dif; y=s1.sq(); P=c[0]*c[1]*c[2]; pi=s[0]*s[1]*s[2]; s2_=[v.sq() for v in s]; Sp=s2_[0]+s2_[1]+s2_[2]; is1=s1.inv(); i1=c1.inv(); i2=i1.sq(); ck,h0=float(d['ck']),float(d['h0']); k=ck*i1; eta=k*h0; out=[]; bh=1+2*ck; ps=t1.inv()+bh*t1; chi=t1.inv()+t1*ck; kc=1+ck; cP=c1-P; Q_=P.sq()-1-Sp
    dg=cP+k*((cP.sq()-Q_)*.5)+eta; e=[]; w2=None; phi1=I(np.maximum(phi1.l,0),np.maximum(phi1.h,0)); Zc=2*cP+((cP.sq()-Q_)*i1)*bh-ps*pi*2; Zc=I(np.maximum(Zc.l,0),np.maximum(Zc.h,0)); H=P*(1+bh)-i1*bh-ps*pi; out.append(('s',dg)); out.append(('s',eta+chi*pi)); out+=[('s',I.of(np.full(1,v))) for v in (ck*(1-h0),h0,ck)]      # ps = psi/c1
    for u in range(3):
        i,j=IN[u+1]; cc,ss=c[i]*c[j],s[i]*s[j]; tt=t[i]*t[j]; ic=c[i].inv()*c[j].inv(); g=s2_[i]+s2_[j]; rho=s[u]*is1; tP,tN,ze,ga,o=(float(d[z][u]) for z in ('tP','tN','zeta','gam','o')); R=c[u]*i1; R2=R.sq()
        if ray and u==0:     # r_2 = 0: off-diagonal of (f-) is dg - w2
            v1=2*(shK[0].sq()+shK[1].sq()); w2=c[0]*df[0].sq()*.5-c1*v1+k*((s2_[1]+s2_[2])*.5-(c1.sq()+c[0].sq())*v1*.5+c1*c[0]*df[0].sq()*.5)+eta+(I.of(ga)-ze)*.5
        if not ray: z=ss-rho-phi1*(tP*.5); out+=[('s',cc-z),('s',cc+z)]
        b0x=(rho*g if ray else rho*g+phi1*tP)*ic*i2; a=(1-R2)-(tt*((1-R2)+2*i2)+b0x).abs(); skip=ray and u==0
        if not skip: out.append(('s',a))
        tc=2+(1+R2-2*i2)*bh      # y+s_u^2 = c1^2+c_u^2-2
        if q==1: b=(tc+i2*(2*bh))-(tt*tc).abs()
        else:
            rd=1-R; n1=ps*s[u]*g if ray else ps*s[u]*g+Zc*tN; b=rd*(2+rd*bh)-(tt*tc+n1*(ic*i1)).abs()
            if not ray: h=c[u]*(1+bh)-i1*bh; xi=-((ps*s[u]+Zc*(tN*.5))*ic)-tt*i1*bh; out+=[('s',h-xi),('s',h+xi)]
        if not skip: out.append(('s',b))
        mu=s[u]*g*chi; out+=[('s',ze-mu),('s',ze+mu),('s',(cc-ss)*k*4-ze+mu),('s',(cc+ss)*k*4-ze-mu)]
        q2=ss*(2*c1+(y+s2_[u])*k); out+=[('s',ga+q2),('s',ga-q2),('s',4*(shp[u]*is1+chp[u]*k)-ga-q2),('s',4*(shm[u]*is1+chm[u]*k)-ga+q2)]
        r2=None if skip else 2+ck*(1+R2)-(R*(c[i]*c[j].inv()+c[j]*c[i].inv())*kc+((I.of(ga)-ze)+dg*(2*o))*(ic*i1)); out+=[] if skip else [('s',a*b-r2.sq())]; e.append(c[u]*df[u].sq()*kc+ga-(w2 if skip else dg*(1-o)))     # r2 = 2 r_u/(c_sc_t c1^2)
    if ray:
        o2=1-w2*dg.inv() if (dg.l>0).all() else None
        if o2 is None: return [('s',I.of(np.full(1,-1.)))],bh          # dg > 0 fails: refuse
        A_,B_=float(d['o'][1]),float(d['o'][2])      # matrix (1; o2,A_,B_) >= 0: the determinant is concave in o2, so the two ends are enough
        for v in (o2.l,o2.h): v=np.atleast_1d(v); out+=[('s',I(1-v*v-A_*A_-B_*B_+2*v*A_*B_-1e-12,v)),('s',I(1-np.abs(v),v)),('s',I(np.full(1,1-max(abs(A_),abs(B_))),v))]
        out+=rayPN(s1,c1,s,s2_,P,Sp,q,bh)
    else:
        one=I.of(np.ones(1)); f=lambda v:I.of(np.full(1,v)); fu=[1+(s2_[IN[u+1][0]]+s2_[IN[u+1][1]])*.5 for u in range(3)]
        for z in ['o','tP']+(['tN'] if q==2 else []): out.append(('m3',[one]*3,[f(v) for v in d[z]]))       # (f-), z-matrix of (P), z-matrix of (N): constant matrices times dg, phi/s1, Z >= 0
        out.append(('m3',[1-pi*is1]*3,[-(s[u]*is1*fu[u])-phi1*(float(d['tP'][u])*.5) for u in range(3)]))
        if q==2: out.append(('m3',[H]*3,[-(ps*s[u]*fu[u])-Zc*(float(d['tN'][u])*.5) for u in range(3)]))
    out.append(('m2',2*e[1],2*e[0],e[0]+e[1]-e[2])); return out,bh
def rayPN(s1,c1,s,s2_,P,Sp,q,bh):
    """(Pa) and (Na) for beta_u = rho_u(1+g_u/2), nu_u = psi s_u(1+g_u/2) (CLAIM_COVER, section 4, ray).  With T = (s3+s4)/s1 in [0,h], h = (s1-s2)/s1, K = 1+(s2^2+s3s4)/2, D = 1-pi'/s1, b_u = |rho_u|(1+g_u/2):
    D-b_2 = h-(s1s2/2)T^2, |b_3 +- b_4| = K T, and (Pa) holds if [1-(s1s2/2)T](D^2+D b2-b3^2-b4^2) >= b2 K^2 T ; (Na) if [1/(1+b y)-(s1s2/2)T](D'^2+D' b2-b3^2-b4^2) >= b2 K^2 T, D' = D-h, b = 1+bh ;  the same with T^2 on the right and h in place of 1 on the left"""
    is1=s1.inv(); T=(s[1]+s[2]); T=I(np.maximum(T.l,0),np.maximum(T.h,0))*is1; rho=[v*is1 for v in s]; b2=rho[0]*(1+(s2_[1]+s2_[2])*.5); b3=(rho[1]*(1+(s2_[0]+s2_[2])*.5)).sq(); b4=(rho[2]*(1+(s2_[0]+s2_[1])*.5)).sq(); K=1+(s2_[0]+s[1]*s[2])*.5; D=1-(s[0]*s[1]*s[2])*is1; m=s1*s[0]*.5*T; W=D.sq()+D*b2-b3-b4
    h=1-rho[0]; h=I(np.maximum(h.l,0),np.maximum(h.h,0)); mm=s1*s[0]*.5; both_=lambda u,v:I(np.maximum(u.l,v.l),np.maximum(u.h,v.h))      # two sufficient forms (h >= T, or h itself): one of them is enough at each point
    out=[('s',D),('s',W),('s',both_((1-m)*W-b2*K.sq()*T,(h-mm*T.sq())*W-b2*K.sq()*T.sq()))]
    if q==2: D1=D-h; W1=D1.sq()+D1*b2-b3-b4; g=(1+s1.sq()*(1+bh)).inv(); out+=[('s',D1),('s',W1),('s',both_((g-m)*W1-b2*K.sq()*T,(h*g-mm*T.sq())*W1-b2*K.sq()*T.sq()))]
    return out
def parts(x,h,cut):
    g=[np.linspace(x[i]-h[i],x[i]+h[i],cut+1) for i in range(4)]; ix=np.array(list(itertools.product(range(cut),repeat=4))); lo=np.stack([g[i][ix[:,i]] for i in range(4)],1); hi=np.stack([g[i][ix[:,i]+1] for i in range(4)],1)
    e=1e-13; keep=(hi[:,0]>=lo[:,1]-e)&(hi[:,1]>=lo[:,2]-e)&(hi[:,2]>=np.maximum(np.maximum(lo[:,3],-hi[:,3]),0)-e)&(hi[:,0]>=lo[:,1]+lo[:,2]+lo[:,3]-e); lo,hi=lo[keep],hi[keep]; lo[:,2]=np.maximum(lo[:,2],0); lo[:,1]=np.maximum(lo[:,1],0); return lo,hi
def check(x,h,d,q,cut=5,report=False,ray=False):
    """d: constants from `derive`.  True if all conditions hold on the part of the box |X-x| <= h inside the chamber (walls: X1 >= X_u, X1 >= -X_u are used)"""
    lo,hi=parts(x,h,cut)
    if len(lo)==0: return True
    if (lo[:,0]<=0).any(): return False
    def ch(l,h): a=np.where((l<=0)&(h>=0),0.,np.minimum(np.abs(l),np.abs(h))); return I(np.cosh(a)*(1-5e-15),np.cosh(np.maximum(np.abs(l),np.abs(h)))*(1+5e-15))
    def sh(l,h): a,b=np.sinh(l),np.sinh(h); return I(a-5e-15*np.abs(a),b+5e-15*np.abs(b))
    X=[(lo[:,i],hi[:,i]) for i in range(4)]; c1,s1=ch(*X[0]),sh(*X[0]); c=[ch(*X[i]) for i in (1,2,3)]; s=[sh(*X[i]) for i in (1,2,3)]; m=[(np.maximum(X[0][0]-X[i][1],0),np.maximum(X[0][1]-X[i][0],0)) for i in (1,2,3)]; pl=[(np.maximum(X[0][0]+X[i][0],0),np.maximum(X[0][1]+X[i][1],0)) for i in (1,2,3)]
    hf=lambda v:(v[0]/2,v[1]/2); dc=[2*sh(*hf(a))*sh(*hf(b)) for a,b in zip(pl,m)]; shm,shp=[sh(*a) for a in m],[sh(*a) for a in pl]; phi=shm[0]*shp[0]-s[1].sq()-s[2].sq()-(s[0]*s[1]*s[2])*s1.inv()*2
    tn=lambda l,h:I(np.tanh(l)-3e-15,np.tanh(h)+3e-15); t=[tn(*X[i]) for i in (1,2,3)]; df=[2*sh((X[a][0]+X[b][0])/2,(X[a][1]+X[b][1])/2)*sh((X[a][0]-X[b][1])/2,(X[a][1]-X[b][0])/2) for a,b in ((2,3),(1,3),(1,2))]
    global shK; shK=(sh((X[2][0]+X[3][0])/2,(X[2][1]+X[3][1])/2)*2**-.5,sh((X[2][0]-X[3][1])/2,(X[2][1]-X[3][0])/2)*2**-.5)
    L,bh=conds2(c1,s1,tn(*X[0]),c,s,t,q,d,(dc,df,[ch(*a) for a in m],[ch(*a) for a in pl],shm,shp,phi),ray); L.append(('s',I.of(np.full(1,(6-2*q)-(bh-1)*q-1e-9)))); res=[]
    for n,z in enumerate(L):
        if z[0]=='s': v=z[1].l.min()
        elif z[0]=='m3': v=pos3(z[1],z[2]).min()
        else: a,b,o=z[1],z[2],z[3].abs(); v=min(a.l.min(),b.l.min(),(a.l*b.l-o.h**2*(1+1e-12)).min())
        if not v>=0 and not report: return False
        res.append((float(v),n))
    return sorted(res)[:6] if report else True
if __name__=='__main__':
    np.set_printoptions(precision=3,suppress=True,linewidth=200); lim=float(sys.argv[2]); B=np.load(sys.argv[1])[:,:4]; rng=np.random.default_rng(0); B=B[(B[:,0]>.5)]; B=B[rng.permutation(len(B))]; Pq={q:Prop(q) for q in (1,2)}; n=0; res={1:[],2:[]}
    for x in B:
        if time.time()-T0>lim: break
        n+=1
        for q in (1,2):
            p,t=Pq[q].solve(x); w=0
            if t>1e-7:
                for j in range(12):
                    h=.1*2.**(-j/2)
                    if check(x,np.full(4,h),derive(x,p,q),q): w=h; break
            res[q].append((t,w,*x))
    for q in (1,2):
        r=np.array(res[q]); ok=r[:,0]>1e-7; print('q',q,'points',len(r),'feasible',ok.sum(),'boxes found',(r[:,1]>0).sum(),'half-width quantiles',np.quantile(r[r[:,1]>0,1],[0,.1,.5,.9]).round(4) if (r[:,1]>0).any() else ''); 
        for z in r[~ok][:9]: print('   infeasible t %.1e'%z[0],z[2:])
        for z in r[ok&(r[:,1]==0)][:5]: print('   no box t %.1e'%z[0],z[2:])
    print('RESULT ecover sample %.0f s'%(time.time()-T0))
