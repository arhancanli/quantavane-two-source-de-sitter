"""Programs C and D on the solutions with O4/D6, O5/D5 and O5/D7 (floating point). C: residuals of appendix B of arXiv:2201.04152; D: potential, gradient."""
import sys,io,contextlib,itertools as it,numpy as np, torus_dual as dual, equations_c as EC
with contextlib.redirect_stdout(io.StringIO()): import potential_check as D
v=dual.point(); f,H,F=dual.fields(v); S={'O4 4 + D6 123':(f,H,F,0),'O5 34 + D5 12':(*dual.dual(3,f,H,F,(1,1,-1)),3),'O5 46 + D7 1236':(*dual.dual(6,f,H,F,(1,1,-1)),6)}
for nm,(f,H,F,z) in S.items():
    (p1,D1),(p2,D2)=dual.SRC[z]; best=None
    for flip in it.chain.from_iterable(it.combinations(range(1,7),j) for j in range(0,3)):
        for Hs in (1,-1):
            for s in (1,-1):
                m=lambda k:(-1)**sum(i in flip for i in k); Fs={0:s,2:s*Hs,4:s,1:s,3:s*Hs,5:s}
                r,inv=EC.residuals({k:x*m(k) for k,x in f.items()},{k:Hs*x*m(k) for k,x in H.items()},{q:{k:Fs[q]*x*m(k) for k,x in A.items()} for q,A in F.items()},[(p1,D1,(p1+1)*v['t4']),(p2,D2,-(p2+1)*v['T'])],4.)
                w=max(r,key=lambda k:abs(r[k]))
                if best is None or abs(r[w])<best[0]: best=(abs(r[w]),w,flip,Hs,s,inv)
    allc=max(globals().get('allc',0.),best[0]); print(nm,'| C: max residual %.1e (%s) after reflection %s, H sign %d, RR sign %d;'%best[:5],{k:round(float(x),4) for k,x in best[5].items()},'| parity violations under the O-plane:',EC.parity_ok(f,H,F,p1,D1))
    A=np.zeros((6,6,6))
    for (a,b,c),x in f.items(): A[a-1,b-1,c-1]+=x; A[a-1,c-1,b-1]-=x
    z0=lambda X:{tuple(i-1 for i in k):x for k,x in X.items()}
    D.run(nm,A,z0(H),{q:z0(X) for q,X in F.items()},[([i-1 for i in D1],v['t4']),([i-1 for i in D2],-v['T'])])
print('RESULT program C, largest residual over the three solutions below 1e-11:',allc<1e-11)
