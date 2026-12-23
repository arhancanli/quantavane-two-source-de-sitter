"""Second variation of the 4d potential at the certified points (floating point): m57 = O5/O7, s66 = O6/O6, m4 = O4/D6 (Section 4 of the paper), s6 = O6/D6 (Section 3).
Fields: O-even metric (all off-diagonal moduli that the projections allow), 4d dilaton, B, C allowed by the projections; Mp=1, V=Lam.
eta = min eigenvalue of K^-1 V''/V.  usage: second_variation.py m57 s66 m4 s6"""
import sys,json,numpy as np
from itertools import combinations
from classes import *
from points import M57,S66
def comps(cl):
    if cl=='m4':
        P={l.split('=')[0].strip():float(l.split('=')[1]) for l in open('torus_point60.txt')}; nu,c,k,q,w=(P[a] for a in('nu','c','k','q','w'))
        S={'f_415':P['al'],'f_145':nu,'f_245':c,'H_136':-c*k,'H_236':nu*k,'F2_13':-c*q,'F2_23':nu*q,'F4_1345':nu*w,'F4_2345':c*w,'t0':P['t4'],'t1':-P['T']}
        for a,v in P.items():
            if a[0]=='H': S['H_'+a[1:]]=v
            if a[0]=='F': S['F%d_'%(len(a)-1)+a[1:]]=v
        return S
    if cl=='s6':
        r,s,A,C,F,p1,p3,h,k,m=(float(v) for v in json.load(open('point6.json')))
        S={'f_156':A,'f_246':-A,'f_345':C,'f_615':-s*C,'f_516':r*A,'f_624':s*C,'f_426':-r*A,'f_534':-s*A,'f_435':s*A,'f_312':-r*C,'f_123':-s*A,'f_213':s*A,'F0_':F,
          'F2_14':-p1,'F2_25':-p1,'F2_36':-p3,'H_456':h,'H_126':k,'H_234':m,'H_135':-m,'t0':2*A*p1+C*p3-F*h,'t1':-(2*r*A*p1-r*C*p3-F*k)}; o={}
        for key,v in S.items():       # e1 and e3 exchanged: classes.py has the D6-branes along e1 e4 e5
            if key in ('t0','t1','F0_'): o[key]=v; continue
            n,ix=key.split('_'); ix=[{'1':'3','3':'1'}.get(z,z) for z in ix]; a,b=(ix[:1],ix[1:]) if n=='f' else ([],ix)
            o[n+'_'+''.join(a+sorted(b))]=v*(-1)**sum(b[x]>b[y] for x in range(len(b)) for y in range(x+1,len(b)))
        return o
    x=M57 if cl=='m57' else S66
    if cl=='m57':
        P,Q,R,b,k,phi,h1,h2,a,c,T5,T7=map(float,x)
        return {'f_314':P,'f_413':-Q,'f_134':-R,'f_256':b,'f_625':k,'f_526':-k,'H_124':h1,'H_356':h2,'F1_4':phi,'F3_156':a,'F3_234':c,'t0':T5,'t1':T7}
    al,be,k1,k2,p1,p2,F,u,v,w,Y,W1,W2,f6,s1,s2=map(float,x)
    S={'f_123':al,'f_145':be,'f_426':-al*k1,'f_536':-al*k2,'f_624':p1,'f_635':p2,'f_246':be*k2,'f_356':be*k1,'f_312':p1*k1,'f_213':-p2*k2,'f_514':p1*k2,'f_415':-p2*k1,'F0_':F,'F2_25':F*u,'F2_34':F*v,'F2_16':F*w,'F6_123456':f6,'t0':F*s1,'t1':F*s2}
    A=EA.Alg(6,{tuple(map(int,k[2:])):v for k,v in S.items() if k[:2]=='f_'}); b=EA.form({(2,5):u,(3,4):v,(1,6):w})
    H=EA.add(EA.add(A.d(b),{(4,5,6):s1},-1),{(2,3,6):s2},-1); bb=EA.wedge(b,b)
    for k,v in H.items(): S['H_'+''.join(map(str,k))]=v
    for k,c in {(2,3,4,5):Y,(1,2,5,6):W1,(1,3,4,6):W2}.items(): S['F4_'+''.join(map(str,k))]=F*bb.get(k,0)/2+c
    return S
def run(cl):
    ops,srcs=CL[cl]; V=content(ops); x=comps(cl); f={};H={};Fs={q:{} for q in ((0,2,4,6) if ops[0][0]%2==0 else (1,3,5))}
    for v in V:
        c=x.get(v[0]+'_'+''.join(map(str,v[1])),0.)
        if v[0]=='f': f[v[1]]=c
        elif v[0]=='H': H[v[1]]=c
        else: Fs[int(v[0][1])][v[1]]=c
    t=[x['t0'],x['t1']]; A=EA.Alg(6,f); fa=np.zeros((6,6,6))
    for (a,b,c),v in A.F.items(): fa[a-1,b-1,c-1]=v
    r=range(1,7); IIA=0 in Fs
    met=[(i,j) for i in r for j in range(i,7) if all((i in D)==(j in D) for _,D in ops)]      # e_i, e_j of the same parity under every projection
    def okB(k): return all(par(k,D)==-1 for _,D in ops)
    Bs=[k for k in combinations(r,2) if okB(k)]
    Cs=[k for q in ((1,3,5) if IIA else (0,2,4)) for k in combinations(r,q) if all(ok('F',k,q+1,ops[:1]) if 0 else par(k,D)==(-1)**((9-p+(8-p-(q+1))//2)%2) for p,D in ops)]
    def comp(T,M,q):   # components in the new orthonormal frame: minors of M
        ks=list(combinations(range(6),q)); return np.array([sum(v*np.linalg.det(M[np.ix_([i-1 for i in k],list(l))]) if q else v for k,v in T.items()) for l in ks])
    def pot(z):
        h=np.zeros((6,6)); n=0
        for (i,j) in met: h[i-1,j-1]=h[j-1,i-1]=z[n] if i==j else z[n]; n+=1
        dl=z[n]; n+=1; B={k:z[n+i] for i,k in enumerate(Bs)}; n+=len(Bs); C={k:z[n+i] for i,k in enumerate(Cs)}
        w,U=np.linalg.eigh(h); E=U@np.diag(np.exp(w/2))@U.T; M=U@np.diag(np.exp(-w/2))@U.T; sg=np.exp(w.sum()/2)
        ff=np.einsum('ai,ijk,jb,kc->abc',E,fa,M,M); R=-.25*(ff**2).sum()-.5*np.einsum('abc,bac->',ff,ff)
        phi=dl+.5*np.log(sg); H1=EA.add(H,A.d(B)); G={q:dict(F) for q,F in Fs.items()}
        for k,v in C.items():
            for kk,vv in A.d({k:v}).items(): G[len(k)+1][kk]=G[len(k)+1].get(kk,0)+vv
            for kk,vv in EA.wedge(H,{k:v}).items(): G[len(k)+3][kk]=G[len(k)+3].get(kk,0)-vv
        F2={}
        for q in Fs:
            T=dict(G[q]); W=B; fac=1.
            for j in (1,2,3):
                if q-2*j in G: T=EA.add(T,EA.wedge(W,G[q-2*j]),1./fac)
                W=EA.wedge(W,B); fac*=(j+1)
            F2[q]=(comp(T,M,q)**2).sum()
        HH=(comp(H1,M,3)**2).sum(); S=np.exp(2*phi)/sg
        src=sum(tt*np.sqrt(np.linalg.det((E@E)[np.ix_([i-1 for i in D],[i-1 for i in D])])) for tt,(p,D) in zip(t,srcs))
        return .5*S**2*(np.exp(-2*phi)*sg*(-R+.5*HH)+.5*sg*sum(F2.values())-np.exp(-phi)*src)
    n=len(met)+1+len(Bs)+len(Cs); K=np.array([.25 if i==j else .5 for i,j in met]+[2.]+[.5]*(len(Bs)+len(Cs)))
    e=np.eye(n)*1e-3; z0=np.zeros(n); V0=pot(z0); g=np.array([(pot(e[i])-pot(-e[i]))/2e-3 for i in range(n)])
    Hs=np.array([[ (pot(e[i]+e[j])-pot(e[i]-e[j])-pot(-e[i]+e[j])+pot(-e[i]-e[j]))/4e-6 for j in range(n)] for i in range(n)])
    D=np.diag(1/np.sqrt(K)); m=np.linalg.eigvalsh(D@Hs@D); k=len(met)+1
    print(cl,'V=%.8f'%V0,'max |V_i| %.1e'%np.abs(g).max(),'fields',n,'(metric',len(met),'dilaton 1, B',len(Bs),', C',len(Cs),')')
    print('  mass^2/V:',np.round(m/V0,3)); print('  metric+dilaton only, smallest:',np.round(np.linalg.eigvalsh((D@Hs@D)[:k,:k])[:3]/V0,3))
for c in sys.argv[1:]: run(c)
print('RESULT done')
