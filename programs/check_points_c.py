"""The two points in program C: printed numbers, all sign choices of the sources, then Newton with 60 digits in all raw variables (f, H, F_q, T10 with R4=4)."""
import sys,itertools,json
import numpy as np
from mpmath import mp,mpf,nstr
from equations_c import *
from points import M57,S66
mp.dps=60
def m57():
    P,Q,R,b,k,ph,h1,h2,a,c,t5,t7=map(mpf,M57)
    f={(3,1,4):P,(1,4,3):R,(4,3,1):Q,(2,5,6):b,(6,2,5):k,(5,6,2):k}
    return f,{(1,2,4):h1,(3,5,6):h2},{1:{(4,):ph},3:{(1,5,6):a,(2,3,4):c}},[(5,(1,2),6*t5),(7,(2,4,5,6),8*t7)]
def s66():
    al,be,k1,k2,p1,p2,F0,u,v,w,Y,W1,W2,f6,s1,s2=map(mpf,S66)
    f={(1,2,3):al,(1,4,5):be,(6,2,4):p1,(6,3,5):p2,(4,6,2):al*k1,(5,6,3):al*k2,(2,4,6):be*k2,(3,5,6):be*k1,(3,1,2):p1*k1,(2,1,3):-p2*k2,(5,1,4):p1*k2,(4,1,5):-p2*k1}
    b={(2,5):u,(3,4):v,(1,6):w}; H=add((1,dd(b,anti(f))),(-s1,{(4,5,6):mpf(1)}),(-s2,{(2,3,6):mpf(1)})); bb=wedge(b,b)
    F4=add((F0/2,bb),(1,{(2,3,4,5):Y,(1,2,5,6):W1,(1,3,4,6):W2}))
    return f,H,{0:{():F0},2:{q:F0*x for q,x in b.items()},4:F4,6:{(1,2,3,4,5,6):f6}},[(6,(1,2,3),7*F0*s1),(6,(1,4,5),7*F0*s2)]
def big(r): 
    w=max(r,key=lambda k:abs(r[k])); return '%s (%s)'%(nstr(abs(r[w]),3),w)
def flat(pt):
    f,H,F,src=pt; K=[('f',k) for k in sorted(f)]+[('H',k) for k in sorted(H) if H[k]!=0]+[(q,k) for q in sorted(F) for k in sorted(F[q]) if F[q][k]!=0]+[('T',i) for i in range(len(src))]
    return K,[f[k] if s=='f' else H[k] if s=='H' else src[k][2] if s=='T' else F[s][k] for s,k in K]
def unflat(K,x,src):
    f={};H={};F={};S=list(src)
    for (s,k),v in zip(K,x):
        if s=='f': f[k]=v
        elif s=='H': H[k]=v
        elif s=='T': S[k]=(S[k][0],S[k][1],v)
        else: F.setdefault(s,{})[k]=v
    return f,H,F,S
def refl(pt,flip,Hs=1,Fs=None):
    f,H,F,src=pt; m=lambda k:(-1)**sum(i in flip for i in k)
    return {k:v*m(k) for k,v in f.items()},{k:Hs*v*m(k) for k,v in H.items()},{q:{k:(Fs or {}).get(q,1)*v*m(k) for k,v in A.items()} for q,A in F.items()},src
def main():
  for nm,pt in (("m57",m57()),("s66",s66())):
      print('=====',nm); R4=mpf(4)
      for s in itertools.product((1,-1),repeat=2):
          r,_=residuals(*pt,R4,sgn=s); print('  printed numbers, Bianchi signs of the two sets',s,'max residual',big(r))
      best=min(itertools.product((1,-1),repeat=2),key=lambda s:max(abs(x) for x in residuals(*pt,R4,sgn=s)[0].values()))
      # bring it to the convention of (B.7),(B.19),(B.20) with +T for both O-planes by reflections/field signs that are symmetries
      found=None
      for flip in itertools.chain.from_iterable(itertools.combinations(I6,j) for j in range(0,3)):
          for Hs in (1,-1):
              for sF in itertools.product((1,-1),repeat=2):
                  Fs={0:sF[0],2:sF[0]*Hs,4:sF[0],6:sF[0]*Hs,1:sF[0],3:sF[0]*Hs,5:sF[0]}
                  q=refl(pt,flip,Hs,Fs); r,_=residuals(*q,R4)
                  if max(abs(x) for x in r.values())<1e-6: found=(flip,Hs,sF[0]); pt=q; break
              if found: break
          if found: break
      print('  map to the signs of the paper: reflect',found and found[0],'H sign',found and found[1],'RR sign',found and found[2])
      if not found: continue
      print('  parity under O%d%s: %s ; under O%d%s: %s'%(pt[3][0][0],pt[3][0][1],parity_ok(*pt[:3],*pt[3][0][:2]) or 'all even',pt[3][1][0],pt[3][1][1],parity_ok(*pt[:3],*pt[3][1][:2]) or 'all even'))
      K,x=flat(pt); src=pt[3]; N=len(x); names=list(residuals(*pt,R4)[0])
      def res(y,R=R4):
          r=residuals(*unflat(K,y,src),R)[0]; return r
      ks=sorted(set().union(*[res([xi*(1+mpf(j)/97) if i==j else xi for i,xi in enumerate(x)]).keys() for j in (0,N//2,N-1)],names))
      J=np.zeros((len(ks),N))
      for j in range(N):      # equations are quadratic: central differences are exact
          xp=list(x);xm=list(x);xp[j]+=1;xm[j]-=1; a=res(xp);b=res(xm)
          for i,k in enumerate(ks): J[i,j]=float((a.get(k,0)-b.get(k,0))/2)
      sv=np.linalg.svd(J,compute_uv=False); rk=int((sv>1e-9*sv[0]).sum()); Ji=np.linalg.pinv(J,rcond=1e-9)
      for it in range(8):
          r=res(x); v=[r.get(k,mpf(0)) for k in ks]
          if it in (0,1,7): print('  iteration',it,'max residual',big(r))
          dx=[-sum((mpf(Ji[j,i])*v[i] for i in range(len(ks)) if v[i]!=0),mpf(0)) for j in range(N)]; x=[p+q for p,q in zip(x,dx)]
      r,inv=residuals(*unflat(K,x,src),R4); grp={}
      for k,v in r.items():
          g=k.split('_')[0]; g='Jacobi' if g[:3]=='Jac' else 'unimodular' if g[:5]=='unimo' else g; grp[g]=max(grp.get(g,mpf(0)),abs(v))
      print('  raw variables',N,'equation components',len(ks),'Jacobian rank',rk,'-> dimension of solution set at R4=4:',N-rk,'smallest kept/first dropped sv %.2e %.2e'%(sv[rk-1],sv[rk] if rk<len(sv) else 0))
      print('  FINAL residual per group:',', '.join('%s %s'%(g,nstr(v,2)) for g,v in grp.items()))
      print('  invariants',{k:nstr(v,10) for k,v in inv.items()},'gsT10',[nstr(s[2],12) for s in unflat(K,x,src)[3]])
      g=anti({k:v for k,v in unflat(K,x,src)[0].items()}); B=np.array([[float(sum(g.get((c,a,d),0)*g.get((d,b,c),0) for c in I6 for d in I6)) for b in I6] for a in I6])
      print('  Killing form eigenvalues',np.round(np.linalg.eigvalsh(B),4),'trace f^a_ab',[nstr(sum(g.get((a,a,b),0) for a in I6),2) for b in I6])
      print('RESULT',nm,'largest residual of all equations below 1e-55:',max(grp.values())<mpf(10)**-55)
if __name__=="__main__": main()
