"""Theorem 33: the second derivatives of the potential in the tilted directions, as polynomial identities over Q in the 25 fields of the normal form, t4, T, the tilts M, N and two axions."""
from flint import fmpq,fmpq_mpoly_ctx,Ordering
import o4d6_lib as L
from o4d6_lib import *
L.HALF=fmpq(1,2); names=FIELDS+['t4','T']+['M%d'%i for i in range(4)]+['N%d'%i for i in range(4)]+['C2','C3']
G=dict(zip(names,fmpq_mpoly_ctx.get(tuple(names),Ordering.degrevlex).gens())); M=[G['M%d'%i] for i in range(4)]; N=[G['N%d'%i] for i in range(4)]; C2,C3,a=G['C2'],G['C3'],G['a']
f,H,F2,F4,j=normal_form(G); P=(f,H,F2,F4,G['t4'],[(G['T'],j)]); C,s2,s3=tilt_form(G,M,N)
def gam(M,N):                                                            # a first derivative that vanishes at a solution
    I=((0,1),(2,2),(3,3)); h={}
    for k,i in I:
        for l,i2 in I: h[i,i2]=M[k]*M[l]+N[k]*N[l]
    h[5,5]=-sum(M[k]**2 for k,_ in I); h[6,6]=-sum(N[k]**2 for k,_ in I); h[5,6]=h[6,5]=-sum(M[k]*N[k] for k,_ in I); return 0,h,form({'46':2*N[1]}),{}
def T1(sB):
    V,V1,V2=potential(P,tilt_direction(M,N,C2,C3,sB)); return V2*fmpq(1,2)-(-4*V+C+((a*C2-2*s3)**2+(a*C3+2*s2)**2)*fmpq(1,4)+3*V1+potential(P,gam(M,N))[1])
V,U1,U2=potential(P,U3); X=tilt_direction(M,N,C2,C3); plus=lambda e: (X[0]+e*U3[0],{k:X[1].get(k,0)+e*U3[1].get(k,0) for k in set(X[1])|set(U3[1])},X[2],X[3])
XU=(potential(P,plus(1))[2]-potential(P,plus(-1))[2])*fmpq(1,4); t=[T1(1)==0, XU==-48*V+12*potential(P,X)[1]+4*U1, U2==20*U1-96*V+8*a*a]; ctl=T1(-1)==0
print('T1, T2, T3:',t,'| control, sign of B reversed (must be False):',ctl)
print('RESULT three identities exact over Q: %s | control fails: %s'%(all(t),not ctl))
