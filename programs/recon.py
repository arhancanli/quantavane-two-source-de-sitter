# recon.py values.bin N inf|fin reduced : interpolates each prime, divides out the known trivial factors, Chinese remainder,
# writes the primitive integer polynomial Q(x) to Q_<system>.txt and counts its real zeros.
# That Q is right is proved afterwards by verify_elim.py; nothing here is assumed there.
import sys,struct,time
from flint import nmod_poly,fmpz_poly,fmpz,arb,ctx
fn,N,sysname=sys.argv[1],int(sys.argv[2]),sys.argv[3]
TR={'inf':[([0,1],138),([1,1],138)],'fin':[([0,1],276),([-10,0,1],43),([-2,1],69)]}[sysname]
raw=open(fn,'rb').read(); a=struct.unpack('<%dQ'%(len(raw)//8),raw); K=len(a)//(N+1)
want={'inf':(285,8),'fin':(511,5)}[sysname]
mod=fmpz(1);acc=None;t0=time.time();last=None;stable=0
for k in range(K):
    p=a[k*(N+1)]; y=a[k*(N+1)+1:(k+1)*(N+1)]
    X=[i+1 for i,v in enumerate(y) if v!=2**64-1]; inv=[0]+[pow(j,-1,p) for j in range(1,N+2)]
    c=[y[i-1] for i in X]; n=len(X)
    if TR and len(sys.argv)>4:      # reduced number of nodes: divide the values first
        for i,x in enumerate(X):
            d=1
            for t,m in TR: d=d*pow(sum(q*x**j for j,q in enumerate(t))%p,m,p)%p
            c[i]=c[i]*pow(d,-1,p)%p
    for j in range(1,n):
        for i in range(n-1,j-1,-1): c[i]=(c[i]-c[i-1])*inv[X[i]-X[i-j]]%p
    r=nmod_poly([c[-1]],p)
    for i in range(n-2,-1,-1): r=r*nmod_poly([-X[i]%p,1],p)+c[i]
    if TR and len(sys.argv)<=4:
        for t,m in TR:
            q=nmod_poly([z%p for z in t],p)**m; r,rm=divmod(r,q); assert rm==0,'trivial factor does not divide'
    co=[int(z) for z in r.coeffs()]
    # normalise: content is removed later; keep the values as they are (integers with a common content)
    if acc is None: acc=[fmpz(z) for z in co]+[]; mod=fmpz(p); deg=len(co)-1
    else:
        assert len(co)-1==deg; iv=pow(int(mod%p),-1,p)
        for i in range(deg+1): acc[i]+=mod*((co[i]-int(acc[i]%p))*iv%p)
        mod*=p
    sym=acc[deg] if 2*acc[deg]<mod else acc[deg]-mod
    if sym==last: stable+=1
    else: stable=0;last=sym
co=[z if 2*z<mod else z-mod for z in acc]; Q=fmpz_poly(co); ct=Q.content(); Q=Q//ct
if Q.leading_coefficient()<0: Q=-Q
print(sysname,'degree',deg,'primes',K,'modulus bits',int(mod).bit_length(),'largest coefficient bits',max(int(abs(z)).bit_length() for z in co),'content bits',int(ct).bit_length(),'after removing content',max(int(abs(z)).bit_length() for z in Q.coeffs()),'leading coefficient unchanged for the last',stable,'primes','%.1fs'%(time.time()-t0))
open('Q_%s.txt'%sysname,'w').write(' '.join(str(z) for z in Q.coeffs())+'\n')
assert Q.gcd(Q.derivative()).degree()==0 and deg==want[0] and stable>=10
ctx.prec=300; r=[z[0] if isinstance(z,tuple) else z for z in Q.complex_roots()]; assert len(r)==deg and all(z.imag==0 or not z.imag.contains(0) for z in r)
R=sorted((z.real for z in r if z.imag==0),key=lambda z: float(z.mid())); assert all(bool(x>0) or bool(x<0) for x in R)
if sysname=='fin': assert all(bool(x*x>10) or bool(x*x<10) for x in R)
A=[x for x in R if x>0 and (sysname=='inf' or x*x>10)]
print('squarefree; real zeros',len(R),'; in the allowed range (x>0 for inf, x>sqrt(10) for fin):',len(A)); assert len(A)==want[1]
for x in A: print('  ',x.str(18,radius=False))
print('RESULT ALL CHECKS PASSED')
