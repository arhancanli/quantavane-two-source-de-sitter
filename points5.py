# representative points left by the hand analysis of uorb.py output: constraint (exact integers), dim g0, rank of the Killing-type form tr_27, and whether Theta lies in e6.Theta (ranks mod p)
import sys; nm=sys.argv[1:]; sys.argv=['x','A4']; exec(open('uorb.py').read().split("if __name__=='__main__':")[0])
H=Fr(1,2)
pts={'A4':[('x0,x1',{0:1,1:1}),('x1',{1:1})],'2A2+A1':[('non-null covector',{5:1}),('null covector',{6:H,7:-H})],
'2A2':[('non-null: idempotent',{9:H,10:-H}),('null, S=0',{17:H,18:H}),('null, S=0, x19',{17:H,18:H,19:1}),('null, S rank 1',{17:H,18:H,8:1}),('null, S rank 1 + x19',{17:H,18:H,8:1,19:1}),('null, S = v v^t generic',{8:1,11:2,10:2,12:4,14:1,13:1,16:2,15:2,18:-H,17:3*H,19:1,20:H})],
'A2':[('l+b, rank b=3',{13:1,19:1,20:1,50:1}),('l+b, rank 2',{13:1,19:1,20:1}),('(e,e1)',{13:1,14:1,3:1,2:-1,31:-1,29:-1,17:1,12:1}),('l+b rank 1+x3',{13:1,17:1,3:1,2:-1}),('l+f rank 3',{13:1,3:1,4:1,48:1}),('l+f rank 2 + a',{13:1,3:1,4:1,0:1}),('b rank 1, generic',{13:1,17:1,1:1,3:1,6:1,8:2,25:1,31:2,0:1,11:-1,2:-1,7:2,23:-1,29:2}),('l+xi+f2+a',{13:1,2:1,3:Fr(-3,2),4:-H,6:1,0:1})],
'A2+A1':[('singlet + Q rank 3',{14:H,2:1,19:1}),('singlet + Q rank 2',{14:H,2:1})],
'3A1':[('l + sigma non-null',{8:1,36:1}),('l + sigma null',{8:1,34:1}),('l + x0',{8:1,0:1}),('null, unnormalised',{8:1,34:1,0:2,1:3,18:2,25:-3,2:4,6:-6,14:9}),('non-null, unnormalised',{8:1,36:1,0:2,1:3,23:2,22:2,30:-3,29:-3,4:4,11:-6,10:-6,16:9})],'2A1':[]}
gens=[]
for a in range(27):
    for b in range(27):
        R=np.zeros((27,27),np.int64); R[a,b]=1; gens.append(3*R+np.trace(R)*np.eye(27,dtype=np.int64)-3*(D[:,b,:]@D[:,a,:].T))
G=np.array(gens)[np.random.default_rng(2).permutation(729)[:230]]; up=np.triu_indices(27,1)
for name in nm:
    U,W,X,cov,eqs,tor,s=setupp(name); Us=np.array(U)
    for lab,c in pts[name]:
        Z=sum(int(2*Fr(x))*Us[i] for i,x in c.items()); x=Xi(Z); con_=np.tensordot(Z,x,([1],[0])); L=x.reshape(27,729); pr=np.random.default_rng(1).integers(0,p,size=(729,60)); mul=lambda A,B:np.rint(np.mod((A%p).astype(object)@(B%p).astype(object),p).astype(float)).astype(np.int64) if False else sum((A[:,[k]]%p*(B[k][None]%p))%p for k in range(A.shape[1]))%p
        r=len(rrefp(L@(pr%1000))); tr=np.einsum('mnp,kpn->mk',x,x); rk=len(rrefp(tr)); o=(np.einsum('gab,bc->gac',G,Z)+np.einsum('ab,gcb->gac',Z,G))[:,up[0],up[1]]; q=np.random.default_rng(3).integers(-9,10,size=(230,95)); o=(q.T@o); a=len(rrefp(o)); b=len(rrefp(np.concatenate([o,Z[up][None]])))
        print('%-7s %-24s constraint %s  dim g0 %2d  rank tr_27 %2d  orbit %d  Theta in e6.Theta: %s'%(name,lab,'0' if not con_.any() else 'NOT 0',r,rk,a,a==b),flush=True)
print('%.2f s'%(time.time()-t0))
