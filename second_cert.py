# program 2, second part: positivity at every level from the data of second.py only (eq. (4.40) of 2009.03347 + |Pi u|^2/6, no reordering of T T, own lemma matrix, own blocks, eigenvalues instead of Cholesky)
# form(u) = <u,a u> + sum <u, n^k T_k u> + sum <T_m u, r^mn T_n u>.   usage: second_cert.py KEY N   (levels 0..N directly, >= N+1 by the lemma)
import sys,json,time,itertools
import second as S2; from second import *
say=S2.say
def quadratic(v,s1,s3,s4):
    Y=v; BT=v.BT.transpose(0,1,3,2) if s4 else v.BT; a=v.M0+v.P0.T@v.P0/6; n=s1*(v.N-v.N.transpose(0,2,1))/2+s3*np.einsum('ai,maj->mij',v.P0,v.P1,optimize=True)/6
    n=n-s3*np.einsum('mai,aj->mij',v.P1,v.P0,optimize=True)/6; n=(n-n.transpose(0,2,1))/2       # P0^T P1 T + (P1 T)^T P0, T antisymmetric
    r=np.einsum('mn,ij->mnij',v.G,np.eye(70))-BT+np.einsum('mai,naj->mnij',v.P1,v.P1,optimize=True)/6
    r=(r+r.transpose(1,0,3,2))/2; return a,n,r
def main():
    key=sys.argv[1]; X=embedding(); pts=json.load(open('points.json'))
    if key not in pts['points']: sys.exit('second_cert: points.json lacks '+key)
    NN=pts['points'][key]['N'] if sys.argv[2]=='auto' else int(sys.argv[2]); o,sx,s2,dr,sg7=pts['signs']; T1=Tops(1)
    zg=2**(-4/3)*(-1+3**.5*1j); v0=Vac(X,coset(np.array([zg.real]*7+[zg.imag]*7),o,sx,s2,dr,sg7),o); idx=v0.idx
    def build(a,n,r,T,A=None):
        D=T[idx[0]].shape[0]; Tm=[T[m].toarray() for m in idx]; W=np.array([-Tm[m]@Tm[k] for m in range(21) for k in range(21)])
        return np.kron(a,np.eye(D))+np.einsum('mij,mxy->ixjy',n,np.array(Tm),optimize=True).reshape(70*D,70*D)+np.einsum('kij,kxy->ixjy',r.reshape(441,70,70),W,optimize=True).reshape(70*D,70*D)
    a,n,r=quadratic(v0,1,1,1); e=np.linalg.eigvalsh(build(a,n,r,T1))*(-1.5/v0.V); u,c=np.unique(np.round(e,5)+0.0,return_counts=True); say('G2 level 1 (want 0x154 1.5x128 5x108 6x56 9x42 12x2):',' '.join('%gx%d'%z for z in zip(u,c)))
    if not (len(u)==6 and abs(e-np.repeat([0,1.5,5,6,9,12],[154,128,108,56,42,2])).max()<1e-6): sys.exit('second_cert: G2 test failed')
    if key in pts['z']: S=coset(solve(np.array(pts['z'][key],float)),o,sx,s2,dr,sg7)
    else: S=sl.expm(np.tensordot(np.array(pts['points'][key]['phi']),noncompact(o),(0,0)))
    v=Vac(X,S,o); L2=-1.5/v.V; a,n,r=[x*L2 for x in quadratic(v,1,1,1)]; say(key,'V',v.V,'level 0, first term',np.round(np.linalg.eigvalsh(a)[:3],5))
    # lemma: zeros <T_m u, w^mn T_n u> = 0 for 4-forms w, <T_m u, F^mn T_n u> + (1/2) F^mn c_mn^k <u, T_k u> = 0 with F^mn = f c_mn^k n^k
    lab=[prs[m] for m in idx]; R7=[(E(p,q)-E(q,p))[:7,:7] for p,q in lab]; cs=np.array([[[-np.trace((R7[i]@R7[j]-R7[j]@R7[i])@R7[k])/2 for k in range(21)] for j in range(21)] for i in range(21)])
    g=np.einsum('mnii->mn',r)/70; wf=np.zeros((21,21)); pos={p:i for i,p in enumerate(lab)}
    for q4 in itertools.combinations(range(7),4):
        i1,i2,i3,i4=q4; h=[(pos[i1,i2],pos[i3,i4],1),(pos[i1,i3],pos[i2,i4],-1),(pos[i1,i4],pos[i2,i3],1)]; cf=sum(s*g[x,y] for x,y,s in h)/3
        for x,y,s in h: wf[x,y]=wf[y,x]=-cf*s
    # reordering done by the program: r_a = part of r^mn antisymmetric in (m,n); r_a^mn T_m T_n = (1/2) r_a^mn c_mn^k T_k, so r -> r - r_a, n^k -> n^k - (1/2) r_a^mn c_mn^k
    ra=(r-r.transpose(1,0,2,3))/2; n1=n-np.einsum('mnij,mnk->kij',ra,cs,optimize=True)/2; R=(r-ra).transpose(0,2,1,3).reshape(1470,1470); say('after reordering: |antisymmetric part| %.3f, r - G x 1 = %.1e, n antisymmetric up to %.1e'%(np.linalg.norm(ra),np.linalg.norm((r-ra)-np.einsum('mn,ij->mnij',v.G*L2,np.eye(70))),abs(n1+n1.transpose(0,2,1)).max()))
    T3=Tops(3); u=np.random.default_rng(5).normal(size=(70,T3[idx[0]].shape[0])); w=np.array([(T3[m]@u.T).T for m in idx]); f1=np.einsum('kij,ix,kjx->',n,u,w,optimize=True)+np.einsum('mix,mnij,njx->',w,r,w,optimize=True); f2=np.einsum('kij,ix,kjx->',n1,u,w,optimize=True)+np.einsum('mix,mnij,njx->',w,r-ra,w,optimize=True); say('reordering identity on a random element of level space P_3',f1,f2); assert abs(f1-f2)<1e-8*abs(f1)
    nold=n; n=n1; FF=np.einsum('mnk,kij->minj',cs,n,optimize=True).reshape(1470,1470); g=np.einsum('mnii->mn',r)/70
    best=(-9,); cl=(NN+1)*(NN+6)
    for t in np.linspace(-.2,1.8,11):
        for f in np.linspace(-.2,.04,13):
            K=R+t*np.kron(wf,np.eye(70))+f*FF; lam,U=np.linalg.eigh((K+K.T)/2); 
            if lam[0]<=1e-3: continue
            B=U.T@((1+5*f)*n).transpose(0,2,1).reshape(1470,70)
            for s in lam[0]*np.linspace(.1,.98,23):
                m=np.linalg.eigvalsh(a+(2.25+s*cl)*np.eye(70)-B.T@(B/(lam-s)[:,None])/4)[0]
                if m>best[0]: best=(float(m),float(t),float(f),float(s))
    say('lemma at l0 =',NN+1,'best (margin,t,f,s)',best); ok=best[0]>0
    if ok:
        _,t,f,s=best; Q=np.zeros((1540,1540)); Q[:70,:70]=a+(2.25+s*cl)*np.eye(70); Q[70:,70:]=R+t*np.kron(wf,np.eye(70))+f*FF-s*np.eye(1470); B=((1+5*f)*n).transpose(0,2,1).reshape(1470,70)/2; Q[70:,:70]=B; Q[:70,70:]=B.T
        m=np.linalg.eigvalsh((Q+Q.T)/2)[0]; ok=m>1e-6; say('smallest eigenvalue of the lemma matrix',m)
    n=nold
    sig=np.array([[1,1,1,-1,-1,-1,-1,1],[1,-1,-1,1,1,-1,-1,1],[1,-1,1,-1,1,-1,1,-1]])[:pts['points'][key]['z2']]; low=9
    d56=[np.r_[x,x] for x in [np.array([t_[i]*t_[j] for i,j in prs]) for t_ in sig]]; cb=np.array([sum(int(round((d[:,None]*b*d[None,:]*b).sum()))<0 and 2**j for j,d in enumerate(d56)) for b in v.B])
    for lev in (NN,NN-1):
        if lev<0: continue
        T=Tops(lev) if lev else {m:sp.csr_matrix((1,1)) for m in idx}; st=list(itertools.combinations_with_replacement(range(7),lev)); cx=np.array([sum((np.prod([t_[i] for i in s_])<0)*2**j for j,t_ in enumerate(sig)) for s_ in st]); nc=2**len(sig); W={}
        Tm=[T[m] for m in idx]; TT=[[-(Tm[m]@Tm[k]) for k in range(21)] for m in range(21)]; S_={c:np.where(cx==c)[0] for c in range(nc)}; I_={c:np.where(cb==c)[0] for c in range(nc)}
        for blk in range(nc):
            cl_=[c for c in range(nc) if len(I_[c]) and len(S_[blk^c])]; sz=[len(I_[c])*len(S_[blk^c]) for c in cl_]; of=np.cumsum([0]+sz); A=np.zeros((of[-1],of[-1]))
            for x,c in enumerate(cl_):
                for y,d in enumerate(cl_):
                    if y>x: continue
                    si,sj=S_[blk^c],S_[blk^d]; t1=np.array([M_[si][:,sj].toarray() for M_ in Tm]); t2=np.array([TT[m][k][si][:,sj].toarray() for m in range(21) for k in range(21)]); ii=np.ix_(I_[c],I_[d])
                    z=np.tensordot(n[:,I_[c]][:,:,I_[d]],t1,(0,0))+np.tensordot(r.reshape(441,70,70)[:,I_[c]][:,:,I_[d]],t2,(0,0))
                    if c==d: z=z+a[ii][:,:,None,None]*np.eye(len(si))[None,None]
                    z=z.transpose(0,2,1,3).reshape(sz[x],sz[y]); A[of[x]:of[x+1],of[y]:of[y+1]]=z; A[of[y]:of[y+1],of[x]:of[x+1]]=z.T
            m=float(sl.eigh(A,eigvals_only=True,subset_by_index=[0,0],overwrite_a=True,check_finite=False)[0]) if A.shape[0]<21000 else None; low=min(low,m); say('P_%d block %d dimension %d lowest eigenvalue %.6f'%(lev,blk,of[-1],m))
    ok=ok and low>-2.25+1e-6; print('RESULT 2',key,'lowest eigenvalue on levels 0..%d: %.6f;'%(NN,low),'all levels stable' if ok else 'not confirmed',flush=True)
main()
