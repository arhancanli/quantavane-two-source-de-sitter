# program 2: the same physical masses from (4.40) of arXiv:2009.03347 term by term (second.py: own 56, own X), no reordering, no Pi^T Pi added, compressed to ker Pi; harmonics from the Casimir operator.
# usage: levels2.py POINT.npy NMAX NAME       writes spectrum2_NAME.json and compares with spectrum1_NAME.json
import sys, json, os, itertools, numpy as np
import second as S2; from second import *
say=S2.say; sig=np.array([[1,1,1,-1,-1,-1,-1,1],[1,-1,-1,1,1,-1,-1,1]]); c56=np.array([sum(int(s[i]*s[j]<0)<<k for k,s in enumerate(sig)) for i,j in prs]*2)
def level(v,n,L2):
    a=v.M0*L2; nn=(v.N-v.N.transpose(0,2,1))/2*L2; r=(np.einsum('mn,ij->mnij',v.G,np.eye(70))-v.BT.transpose(0,1,3,2))*L2; r=(r+r.transpose(1,0,3,2))/2
    T=[t.toarray() for t in (Tops(n)[m] for m in v.idx)]; st=list(itertools.combinations_with_replacement(range(7),n)); cs=np.array([sum(int(np.prod([s[i] for i in q])<0)<<k for k,s in enumerate(sig)) for q in st]); C=-sum(t@t for t in T); Hh=[]
    for c in range(4):
        i=np.nonzero(cs==c)[0]; w,U=np.linalg.eigh(C[np.ix_(i,i)]); Hh.append((i,U[:,abs(w-n*(n+5))<1e-6]))
    cb=np.array([[int(c56[x]^c56[y]) for x,y in zip(*np.nonzero(abs(p)>1e-9))][0] for p in v.B]); I_=[np.nonzero(cb==c)[0] for c in range(4)]; A_=[np.nonzero(c56==c)[0] for c in range(4)]; all_=[]
    red=[[[Hh[c][1].T@t[np.ix_(Hh[c][0],Hh[d][0])]@Hh[d][1] for d in range(4)] for c in range(4)] for t in T]
    for b in range(4):
        dm=[Hh[b^c][1].shape[1] for c in range(4)]; o=np.cumsum([0]+[len(I_[c])*dm[c] for c in range(4)]); p=np.cumsum([0]+[len(A_[c])*dm[c] for c in range(4)]); M=np.zeros((o[-1],o[-1])); Pi=np.zeros((p[-1],o[-1]))
        for c in range(4):
            for e in range(4):
                if not dm[c]*dm[e]*len(I_[e]): continue
                t1=np.array([red[m][b^c][b^e] for m in range(21)]); t2=np.array([-sum(red[m][b^c][f]@red[k][f][b^e] for f in range(4)) for m in range(21) for k in range(21)])
                if len(I_[c]):
                    z=np.tensordot(nn[:,I_[c]][:,:,I_[e]],t1,(0,0))+np.tensordot(r.reshape(441,70,70)[:,I_[c]][:,:,I_[e]],t2,(0,0))
                    if c==e: z=z+a[np.ix_(I_[c],I_[c])][:,:,None,None]*np.eye(dm[c])[None,None]
                    M[o[c]:o[c+1],o[e]:o[e+1]]=z.transpose(0,2,1,3).reshape(o[c+1]-o[c],o[e+1]-o[e])
                q=np.tensordot(v.P1[:,A_[c]][:,:,I_[e]],t1,(0,0))
                if c==e: q=q+v.P0[np.ix_(A_[c],I_[c])][:,:,None,None]*np.eye(dm[c])[None,None]
                Pi[p[c]:p[c+1],o[e]:o[e+1]]=q.transpose(0,2,1,3).reshape(p[c+1]-p[c],o[e+1]-o[e])
        if not M.size: continue
        _,s,Vt=np.linalg.svd(Pi,full_matrices=True); rk=int((s>1e-6*s[0]).sum()); K=Vt[rk:].T; Q=K.T@M@K; e,w=np.linalg.eigh((Q+Q.T)/2); u=K@w[:,0]
        say('level',n,'block',b,'fields',len(M),'rank of Pi',rk,'asymmetry on physical fields %.0e'%abs(Q-Q.T).max(),'lowest physical',np.round(e[:4],6),'|Pi u| %.0e residual %.0e'%(np.linalg.norm(Pi@u),np.linalg.norm(M@u-e[0]*u))); all_.append(e)
    return np.sort(np.concatenate(all_))
if __name__=='__main__':
    X=embedding(); S=np.load(sys.argv[1]); nmax=int(sys.argv[2]); name=sys.argv[3]; v=Vac(X,S,1); L2=-1.5/v.V; say(name,'V %.12f'%(4*v.V)); out={'V':4*v.V}; f='spectrum1_%s.json'%name; one=json.load(open(f)) if os.path.exists(f) else {}; worst=0
    P0=v.P0; w,U=np.linalg.eigh(P0.T@P0); K=U[:,w<1e-9*w[-1]]; e0=np.linalg.eigvalsh(K.T@v.M0@K)*L2; out['0']=list(e0); say('level 0, physical:',np.round(e0[:8],6))
    for n in range(1,nmax+1):
        e=level(v,n,L2); out[str(n)]=list(e); json.dump(out,open('spectrum2_%s.json'%name,'w')); k=one.get(str(n)); d=float(max(abs(e-np.array(k)))) if k and len(k)==len(e) else None; worst=max(worst,d if d is not None else 9)
        say('>>>',name,'level',n,'number of physical masses',len(e),'lowest',np.round(e[:6],6),'BELOW THE BOUND: %d'%(e<-2.25).sum() if e[0]<-2.25 else 'above the bound','largest difference to program 1:',d)
    lo={n:min(out[str(n)]) for n in range(1,nmax+1)}; print('RESULT',name,'lowest physical m^2 L^2 per level:',{n:round(x,6) for n,x in lo.items()},'two programs differ by at most %.1e'%worst,'UNSTABLE at levels %s'%[n for n in lo if lo[n]<-2.25-1e-6] if min(lo.values())<-2.25-1e-6 else 'no mode below the bound at these levels',flush=True)
