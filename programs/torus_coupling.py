"""Coupling of the O4/D6 solution.  (1) kappa = t4/(om |k| |a|) and the constants of Proposition 13 in ball arithmetic.
(2) A test of the counting on random lattices L of R^5 = <a,e4> + <e2,e3,e6> that are preserved by the O4 involution and by the rotation by theta:
the fixed circles are counted with integer matrices (torsion of the cokernel), and the density formula 16/covol(L_-) and the bound are compared with it."""
import sys,numpy as np
from flint import arb,ctx,fmpz_mat
ctx.prec=200; P={}
for l in open('torus_point60.txt'):
    x,y=l.split('='); P[x.strip()]=arb(y.strip())+arb(0,1)*arb(10)**-20
al,nu,c,k,t4=(P[x] for x in('al','nu','c','k','t4')); om=(-al*nu).sqrt(); a=(nu*nu+c*c).sqrt(); ka=t4/(om*abs(k)*a); pi=arb.pi(); cst=16*(1+1/arb(3).sqrt())*3/pi
print('om',om.str(12),' |a|',a.str(12),' kappa',ka.str(12)); print('g_s 2 pi l_s/(n_1 l) >= kappa/%s = %s;  on the torus (theta=2 pi) %s'%(cst.str(8),(ka/cst).str(8),(ka*pi/16).str(8)))
print('g_s <= 0.1 gives l/(2 pi l_s) <=',(arb('0.1')*cst/ka).str(6)); good=bool(ka/cst>arb('0.555')) and bool(ka*pi/16>arb('2.62')) and bool(arb('0.1')*cst/ka<arb('0.181'))
K=float(ka); A=float(a); W=float(om); NU=float(nu); CC=float(c); rng=np.random.default_rng(1)
# coordinates on R^5: (e1,e4,e2,e3,e6); a = nu e1 + c e2
va=np.array([NU,0,CC,0,0]); e4=np.eye(5)[1]
def rot(th):                                                      # Ad exp(th e5/om): a -> cos a - om sin e4 (up to orientation), e4 -> cos e4 + sin a/om
    R=np.eye(5); B=np.stack([va,e4]+list(np.eye(5)[2:]),1); r=np.eye(5); C,S=np.cos(th),np.sin(th); r[:2,:2]=[[C,S/W],[-W*S,C]]; return B@r@np.linalg.inv(B)
TH=np.diag([-1.,1,-1,-1,-1])
def integer(L,M):                                                 # matrix of M in the basis L (columns)
    X=np.linalg.solve(L,M@L); Z=np.rint(X); assert np.abs(X-Z).max()<1e-6; return Z.astype(int)
def snf(Z): D=fmpz_mat([[int(x) for x in r] for r in Z]).snf(); return [abs(int(D[i,i])) for i in range(min(D.nrows(),D.ncols()))]
def primitive(L,v,mx=400):                                        # shortest multiple of v in the lattice
    x=np.linalg.solve(L,v); j=np.argmax(abs(x))
    for m in range(1,mx):
        y=x/x[j]*m
        if np.abs(y-np.rint(y)).max()<1e-6: return np.linalg.norm(v)*m/abs(x[j])
    raise ValueError
def fixed(L):                                                     # total length of the fixed circles / volume, by integer algebra; and 16/covol(L_-)
    Z=integer(L,TH); n=int(np.prod([d for d in snf(np.eye(5,dtype=int)-Z) if d])); dens=n*primitive(L,e4)/abs(np.linalg.det(L))
    N=fmpz_mat([[int(x) for x in r] for r in (np.eye(5,dtype=int)+Z)]); X,r=N.nullspace(); B=np.array([[int(X[i,j]) for j in range(r)] for i in range(5)])
    Hh=fmpz_mat(B.T.tolist()); g=np.prod([d for d in snf(B) if d]); G=L@B; cov=np.sqrt(np.linalg.det(G.T@G))/g; return dens,16/cov      # B spans L_- up to the index g
cnt=0; worst=9.; bad=0; skipped=0; best={}
for trial in range(1500):
    typ=rng.integers(5); th=[np.pi/3,np.pi/2,2*np.pi/3,np.pi,2*np.pi][typ]; s=np.exp(rng.uniform(-1,1)); ua,u4=va/W,e4                   # unit vectors of the rotation-invariant metric
    if typ==1: p=[ua,u4] if rng.random()<.5 else [ua+u4,ua-u4]
    elif typ in(0,2): p=[ua,ua/2+u4*np.sqrt(.75)] if rng.random()<.5 else [u4,u4/2+ua*np.sqrt(.75)]
    else: r=np.exp(rng.uniform(-1.5,1.5)); p=[ua,r*u4] if rng.random()<.5 else [ua+r*u4,ua-r*u4]
    p=[s*x for x in p]; u=np.zeros((5,3)); u[2:]=rng.normal(size=(3,3)); glue=np.zeros((5,3))
    for j in range(3):                                            # glue vectors s_j in P with theta(s)+s and R s - s in the lattice of P
        pa=primitive(np.stack(p+list(np.eye(5)[2:]),1),va); p4=primitive(np.stack(p+list(np.eye(5)[2:]),1),e4); h=rng.integers(0,2)
        if typ==4: glue[:,j]=rng.uniform()*pa*va/A+h*p4*e4/2
        elif typ==3: glue[:,j]=rng.integers(0,2)*pa*va/A/2+h*p4*e4/2
        elif typ==1: glue[:,j]=h*(p[0]+p[1])/2
        elif typ==2: glue[:,j]=0
    L=np.stack([p[0],p[1]]+[u[:,j]+glue[:,j] for j in range(3)],1); tot=0.; ls=[]
    try:
        integer(L,rot(th)); integer(L,TH)
        for M_ in(L,rot(th/2)@L): d1,d2=fixed(M_); bad+=abs(d1/d2-1)>1e-6; tot+=d1; ls.append(primitive(M_,va))
    except AssertionError: skipped+=1; continue
    # source formula with 2 pi l_s=1 and Lam=1:  t4 = g_s (om/th) tot ;  n1=|k nu| V_K, V_K = covolume of the projection of L along P to K (the glue vectors lie in P)
    VK=abs(np.linalg.det(u[2:])); gs=1/(tot*W/th); n1=VK*abs(NU)                                          # both without the factors t4 and |k|
    ratio=gs*W*A/(n1*min(ls)); best[typ]=min(best.get(typ,9.),ratio*float(cst)); cnt+=1; worst=min(worst,ratio*float(cst))
print('lattices',cnt,' skipped',skipped,' wrong densities',bad,' smallest g_s/(bound) by angle 60,90,120,180,360:',[float('%.4f'%best[i]) for i in range(5)])
print('RESULT constants as printed: %s; %d lattices, density formula right on all: %s, bound never violated: %s'%(good,cnt,bad==0,worst>1-1e-6))
