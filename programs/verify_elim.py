# verify_elim.py inf|fin [part parts] : proof in ball arithmetic that R(x) = c * trivial(x) * Q(x) for all x, with Q from recon.py and an integer c.
# Both sides are integer polynomials of degree < N in x (R has degree 81 in the coefficients of the four equations). Two such polynomials that
# differ by less than 1 in absolute value at all N-th roots of unity are equal (Parseval: the sum of the squares of the differences of the
# coefficients is below 1). For lambda=infinity p has the factor (x+1)^3, so x=-1 must not be a node: N is odd there.
import sys,time
from flint import arb,acb,fmpz,fmpz_poly,ctx
from elim import load,peval,value
name=sys.argv[1]; part,parts=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (0,1); assert 0<=part<parts
TR={'inf':[([0,1],138),([1,1],138)],'fin':[([0,1],276),([-10,0,1],43),([-2,1],69)]}[name]
S,dx=load(name); N=dx*81+1; N+=(name=='inf' and N%2==0); assert N>dx*81
Q=fmpz_poly([fmpz(z) for z in open('Q_%s.txt'%name).read().split()]); tr=fmpz_poly([1])
for t,m in TR: tr*=fmpz_poly(t)**m
G=tr*Q; assert G.degree()<N
bits=max(int(abs(c)).bit_length() for c in G.coeffs()); extra=1200 if name=='fin' else 0
ctx.prec=bits+1200+extra; t0=time.time()
x=acb(3); c0=(value(S,x,ctx.prec-200)/peval(G,x)).real.unique_fmpz(); assert c0 is not None and c0!=0
print(name,'N',N,'precision',ctx.prec,'c is an integer with',int(abs(c0)).bit_length(),'bits; %.2f s per value'%(time.time()-t0))
ctx.prec=bits+int(abs(c0)).bit_length()+800+extra; worst=arb(0);cnt=0
x=acb(arb(2)/N).exp_pi_i(); assert not abs(value(S,x,ctx.prec-200)-c0*peval(G+tr*fmpz_poly([0,0,0,0,0,1]),x))<1,'the control was not rejected'
nodes=[j for j in range(N//2+1) if j%parts==part]
if len(sys.argv)>4: nodes=nodes[:int(sys.argv[4])]          # short test, does not count
for j in nodes:
    x=acb(arb(2*j)/N).exp_pi_i(); v=value(S,x,ctx.prec-200); d=abs(v-c0*peval(G,x)); assert d<1,'values differ at node %d'%j
    cnt+=1; worst=max(worst,d.upper())
print(name,'part',part,'of',parts,': equal at',cnt,'roots of unity (the others by complex conjugation); largest difference below %s; control (one coefficient of Q changed by 1) rejected; %.0f s'%(worst.str(3,radius=False),time.time()-t0))
if len(sys.argv)>4: print('short test only')
else: print('RESULT ALL CHECKS PASSED')
