"""Flux quantisation, O6/O6 (floating point): arclength continuation of the family of Theorem 2 from the certified point to both ends, the closed forms of the
section on flux quantisation along it, the bounds, and the integer list for surface groups. Units 2 pi l_s = 1; chi = |orbifold Euler number|;
q = net charge of each set on the cover (O6 = 4), n0 = F_0, N6 = Page number for a left-invariant B."""
import sys; sys.path.insert(0,'.')
import numpy as np
from equations_a import residuals,add,wedge,form,Alg
from points import S66
def res(x):
    al,be,k1,k2,p1,p2,F0,u,v,w,Y,W1,W2,f6,s1,s2=x
    f={(1,2,3):al,(1,4,5):be,(6,2,4):p1,(6,3,5):p2,(4,6,2):al*k1,(5,6,3):al*k2,(2,4,6):be*k2,(3,5,6):be*k1,(3,1,2):p1*k1,(2,1,3):-p2*k2,(5,1,4):p1*k2,(4,1,5):-p2*k1}
    A=Alg(6,f); b={(2,5):u,(3,4):v,(1,6):w}; H=add(A.d(b),{(4,5,6):-s1,(2,3,6):-s2}); P=lambda S:{(a,a):1. for a in S}
    F4=add({k:F0*c/2 for k,c in wedge(b,b).items()},form({(2,3,4,5):Y,(1,2,5,6):W1,(1,3,4,6):W2}))
    r=residuals(6,4,f,1.,H,{0:{():F0},2:{k:F0*c for k,c in b.items()},4:F4,6:{(1,2,3,4,5,6):f6}},[(6,P((1,2,3)),'a',F0*s1),(6,P((1,4,5)),'b',F0*s2)],.5)
    return np.array([v for k,v in r.items() if not(k[0]=='BI' and k[1:] in((4,5,6),(2,3,6)))])      # the two source components define t1, t2
def jac(x):
    J=[]
    for i in range(16): z=np.array(x,complex); z[i]+=1e-30j; J.append(res(z).imag/1e-30)
    return np.array(J).T
x0=np.array(list(map(float,S66))); norm=np.linalg.norm; print('printed point: largest residual %.1e'%abs(res(x0)).max()); side={}
for sg,F0end in((1,400.),(-1,60.)):
    x=x0; T=None; h=.1; L=[x]
    while x[6]<F0end and len(L)<250:                      # one Jacobian per step, then chord iterations
        J=jac(x); n=np.linalg.svd(J)[2][-1]; n*=np.sign(n[8])*sg if T is None else np.sign(n@T); h=min(h,.09*norm(x),1. if x[6]<8 else 1e9)
        y=x+h*n; ok=False; tol=1e-10+1e-14*norm(x)**3; G=np.linalg.pinv(np.vstack([J,n]))
        for it in range(25):
            r=res(y)
            if abs(r).max()<tol: ok=True; break
            if abs(r).max()>1e6: break
            y=y-G@np.append(r,(y-x)@n-h)
        if ok: T=y-x; x=y; L.append(x); h*=1.5 if it<12 else .8
        else: h/=2
        if h<1e-6: break
    side[sg]=L
Z=np.array(side[-1][::-1]+side[1][1:]).T; al,be,k1,k2,p1,p2,F0,u,v,w,Y,W1,W2,f,s1,s2=Z
dl=s1/(2*be); kk=abs(k1*k2); rs=4*kk*np.sqrt(abs(al*be*p1*p2))/abs(dl); rt=rs/F0                    # r1/s1, r1/t1
n6=8*kk*(f-F0*u*v*w-w*Y-(v+dl/k1)*W1-(u-dl/k2)*W2)/(abs(dl)**3*F0); f4=4*np.pi**2                      # N6 = q^3 n6/(4 pi^2 chi n0^2)
print('points %d, F0 at the ends %.1f %.1f, smallest %.3f; f in [%.4f,%.4f]; largest |al s1+be s2|/|al s1| %.0e'%(len(F0),F0[0],F0[-1],F0.min(),f.min(),f.max(),abs((al*s1+be*s2)/(al*s1)).max()))
print('sup r1/t1 = %.5f;  n6 in [%.4f,%.4f], at the ends %.4f %.4f'%(rt.max(),n6.min(),n6.max(),n6[0],n6[-1]))
print('1/sqrt(Lam) <= %.4f g_s l_s for chi>=2 (surface groups), <= %.4f g_s l_s for chi>=1/42'%tuple(2*np.pi*4*rt.max()/(f4*c) for c in(2,1/42)))
S=[]
for q in(1,2,3,4):
    for n0 in range(1,30):
        for chi in range(2,200,2):
            t=q**3*n6/(n0**2*f4*chi)
            for N in range(int(np.ceil(t.min())),int(np.floor(t.max()))+1):
                d=t-N
                for j in np.nonzero(d[:-1]*d[1:]<=0)[0]:
                    c=d[j]/(d[j]-d[j+1]); z=lambda A:A[j]*(1-c)+A[j+1]*c; R=np.sqrt(q*z(rs)/(f4*chi*n0)); S.append(((q,n0,chi,N),z(v),z(F0)/(n0*R),2*np.pi*R))
print('surface groups, left-invariant B, (q,n0,chi,N6):',sorted({s[0] for s in S}))
g=min(S,key=lambda s:s[2]); print('smallest g_s %.2f at'%g[2],g[0],'1/sqrt(Lam) = %.3f l_s'%g[3])
print('RESULT tuples',len({s[0] for s in S}),'solutions',len(S),' g_s >= %.1f'%g[2])
