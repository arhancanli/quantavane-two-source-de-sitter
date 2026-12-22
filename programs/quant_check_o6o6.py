"""Flux quantisation, O6/O6, second program: own form of the equations (1)-(4) of the paper, own continuation of the family, the Page number from a solved B,
and the integer list for surface groups. Shares nothing with quant_family.py but the printed numbers."""
import numpy as np
from itertools import combinations as C
pi=np.pi; R6=range(6); Bs=[list(C(R6,q)) for q in range(7)]; ix=[{k:i for i,k in enumerate(b)} for b in Bs]
def srt(k):
    if len(set(k))<len(k): return 0,None
    s=1; k=list(k)
    for i in range(len(k)):
        for j in range(i): s=-s if k[j]>k[i] else s
    return s,tuple(sorted(k))
D3=[None]*7                                   # D3[q][a,b,c] entries (row,col,sign): d e^K, de^a=-f^a_bc e^bc (b<c)
for q in range(6):
    T=[]
    for j,K in enumerate(Bs[q]):
        for i,a in enumerate(K):
            for b,c in C(R6,2):
                s,m=srt(K[:i]+(b,c)+K[i+1:])
                if s: T.append((a,b,c,ix[q+1][m],j,-s*(-1)**i))
    D3[q]=np.array(T).T
def dmat(f,q):
    a,b,c,r,j,s=D3[q]; M=np.zeros((len(Bs[q+1]),len(Bs[q]))); np.add.at(M,(r,j),s*f[a,b,c]); return M
WD={}
def wedge(p,x,q,y):
    if (p,q) not in WD: WD[p,q]=np.array([(ix[p+q][srt(k+l)[1]],i,j,srt(k+l)[0]) for i,k in enumerate(Bs[p]) for j,l in enumerate(Bs[q]) if not set(k)&set(l)]).T
    r,i,j,s=WD[p,q]; o=np.zeros(len(Bs[p+q])); np.add.at(o,r,s*x[i]*y[j]); return o
IO={}
for q in range(1,7): IO[q]=np.array([(a,ix[q-1][k[:i]+k[i+1:]],j,(-1)**i) for j,k in enumerate(Bs[q]) for i,a in enumerate(k)]).T
def iota(q,x): a,r,j,s=IO[q]; M=np.zeros((6,len(Bs[q-1]))); M[a,r]=s*x[j]; return M
def vec(q,d):
    v=np.zeros(len(Bs[q]))
    for k,x in d.items(): s,m=srt(tuple(int(c)-1 for c in k)); v[ix[q][m]]+=s*x
    return v
def model(x):
    al,be,k1,k2,p1,p2,F0,u,v,w,Y,W1,W2,f6,s1,s2=x; f=np.zeros((6,6,6))
    for b,c,a,z in((2,3,1,al),(4,5,1,be),(2,4,6,p1),(3,5,6,p2),(6,2,4,al*k1),(6,3,5,al*k2),(4,6,2,be*k2),(5,6,3,be*k1),(1,2,3,p1*k1),(1,3,2,-p2*k2),(1,4,5,p1*k2),(1,5,4,-p2*k1)): f[a-1,b-1,c-1]+=z; f[a-1,c-1,b-1]-=z
    b=vec(2,{'25':u,'34':v,'16':w}); H=dmat(f,2)@b-vec(3,{'456':s1,'236':s2}); bb=wedge(2,b,2,b)
    return f,H,{0:np.array([F0]),2:F0*b,4:F0/2*bb+vec(4,{'2345':Y,'1256':W1,'1346':W2}),6:np.array([f6])},F0*s1,F0*s2
def res(x):
    f,H,F,t1,t2=model(x); H2=H@H; n2={q:F[q]@F[q] for q in F}; S=sum(n2.values()); r=[4-t1-t2+S, 3*(t1+t2)+2*H2-sum((5-q)*n2[q] for q in n2)]
    ad=np.transpose(f,(1,0,2))                # ad[b][a,c]=f^a_{bc}
    Ric=np.array([[-.5*np.sum(ad[i]*ad[j])-.5*np.trace(ad[i]@ad[j])+.25*np.sum(f[i]*f[j]) for j in R6] for i in R6])
    E=-Ric+.5*iota(3,H)@iota(3,H).T+.5*sum(iota(q,F[q])@iota(q,F[q]).T for q in(2,4,6))+.5*np.diag([t1+t2,t1,t1,t2,t2,0])-.25*(t1+t2+S)*np.eye(6)
    r+=list(E[np.triu_indices(6)])
    r+=[z for a in R6 for z in (dmat(f,2)@dmat(f,1))[:,a]]                                    # Jacobi
    r+=list(dmat(f,3)@H); r+=list(dmat(f,2)@F[2]-F[0][0]*H-vec(3,{'456':t1,'236':t2})); r+=list(dmat(f,4)@F[4]-wedge(3,H,2,F[2]))
    e=lambda q: np.eye(len(Bs[q]))
    r+=[(dmat(f,2)@B)@H+sum(wedge(2,B,q,F[q])@F[q+2] for q in(0,2,4)) for B in e(2)]
    r+=[(dmat(f,q-1)@c)@F[q]-(wedge(3,H,q-1,c)@F[q+2] if q<6 else 0) for q in(2,4,6) for c in e(q-1)]
    return np.array(r)
def data(x):
    f,H,F,t1,t2=model(x); D=dmat(f,2); B=np.linalg.lstsq(D,H,rcond=1e-9)[0]; err=abs(D@B-H).max(); B2=wedge(2,B,2,B)
    pg=F[6][0]-(wedge(2,B,4,F[4]))[0]+.5*wedge(4,B2,2,F[2])[0]-F[0][0]/6*wedge(4,B2,2,B)[0]
    ad=np.transpose(f,(1,0,2)); K=np.array([[np.trace(ad[i]@ad[j]) for j in R6] for i in R6]); k=abs(np.diag(K)); vV=8/np.sqrt(k.prod())
    ra,rb=np.sqrt(k[3]*k[4]*k[5]),np.sqrt(k[1]*k[2]*k[5]); return dict(n6=(ra/x[14])**3*vV*pg/x[6],rs=ra/x[14],rt=ra/t1,qr=(t1/ra)/(t2/rb),err=err,f=x[13],F0=x[6],v=x[8],pg=pg)
def jac(x):
    J=[]
    for i in range(16): h=1e-6*max(1e-3,abs(x[i])); e=np.zeros(16); e[i]=h; J.append((res(x+e)-res(x-e))/(2*h))
    return np.array(J).T
P=np.array([-2.068266433037,5.128891504979,-1.246782137061,-0.229499390358,-0.467270754532,0.152829724247,6.325770506549,-0.024293311357,1.029,-0.671935208245,-0.222660675410,-0.091677885138,7.465080413688,-0.566708109188,12.898752465413,5.201524876550])
if __name__=='__main__':
    d=data(P); print('printed point: equations',len(res(P)),'max residual %.1e'%abs(res(P)).max(),{k:round(float(z),7) for k,z in d.items()})
    def cont(sg,F0max,smax=45):
        x=P.copy(); T=None; h=.3; L=[(x,data(x))]
        while x[6]<F0max and len(L)<smax:
            J=jac(x); n=np.linalg.svd(J)[2][-1]; n*=np.sign(n[8])*sg if T is None else np.sign(n@T); h=min(h,.12*np.linalg.norm(x)); y=x+h*n; ok=0; G=np.linalg.pinv(np.vstack([J,n]))
            for it in range(25):                       # chord iterations with the Jacobian of the previous point
                r=res(y); m=abs(r).max()
                if m<1e-8: ok=1; break
                if m>1e6: break
                y=y-G@np.append(r,(y-x)@n-h)
            if ok: T=n; x=y; L.append((x,data(x))); h*=1.5 if it<12 else .8
            else: h/=2
            if h<1e-6: break
        return L
    A=cont(1,110); B=cont(-1,18); L=B[::-1]+A[1:]; g=lambda k: np.array([d[k] for _,d in L])
    print('own continuation:',len(L),'points, F0 at ends %.1f %.1f; n6 in [%.4f,%.4f], ends %.4f %.4f; sup r1/t1 %.5f; f in [%.4f,%.4f]; q1/q2-1 max %.1e; dB=H err %.1e; min F0^2/rs %.3f'%(g('F0')[0],g('F0')[-1],g('n6').min(),g('n6').max(),g('n6')[0],g('n6')[-1],g('rt').max(),g('f').min(),g('f').max(),abs(g('qr')-1).max(),g('err').max(),(g('F0')**2/g('rs')).min()))
    f4=4*pi**2; tot=0; gm=1e9
    tg={}
    for q in(1,2,3,4):
        for n0 in range(1,30):
            for chi in range(2,200,2):
                for N in range(1,200):
                    z=-N*f4*chi*n0*n0/q**3
                    if z<g('n6').min()-.05: break
                    if z<=g('n6').max(): tg.setdefault(round(z,9),[]).append((q,n0,chi,-N))
    for z,ls in sorted(tg.items()):
        m=g('n6')-z
        for j in np.nonzero(m[:-1]*m[1:]<=0)[0]:
            w=m[j]/(m[j]-m[j+1]); x=L[j][0]*(1-w)+L[j+1][0]*w
            for it in range(12):
                f0=data(x)['n6']-z; gr=np.array([(data(x+e)['n6']-data(x-e)['n6'])/(2*h) for i in range(16) for h in[1e-6*max(1e-3,abs(x[i]))] for e in[h*np.eye(16)[i]]]); s=np.linalg.lstsq(np.vstack([jac(x),gr]),np.append(res(x),f0),rcond=None)[0]; x=x-s
                if abs(s).max()<1e-9: break
            d=data(x); print('n6=%.6f v=%.4f residual %.1e'%(d['n6'],d['v'],abs(res(x)).max()),end=' : ')
            for(q,n0,chi,N) in ls: i2=q*d['rs']/(f4*chi*n0); gs=d['F0']/(n0*i2**.5); tot+=1; gm=min(gm,gs); print((q,n0,chi,N),'g_s %.2f L %.4f l_s'%(gs,2*pi*i2**.5),end='; ')
            print()
    print('RESULT tuples',sum(map(len,tg.values())),'solutions',tot,'min g_s %.3f'%gm)
