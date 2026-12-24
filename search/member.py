"""Control: do the starting cells of run.py contain every point of the corner |k| <= 0.01?  Pure Python, random letter values, logarithmic into every corner.  Written from the DEFINITIONS of the charts (README), not read from the C++ program.
Letters j = 1/l, S = Sigma, B = (j/2) x difference of the eigenvalues of Q2.  In the second blow-up (H2) and in the chart LB the letter restricted by JR is j/h or j/rho, NOT j."""
import random,math
def point(r):
    U=r.random; L=lambda a,b:10**r.uniform(a,b); P=lambda *f:r.choice(f)()
    j=P(U,lambda:L(-7,0),lambda:1-L(-9,-.3),lambda:r.uniform(.05,.45)); l=1/j; sl=P(lambda:L(-12,0),lambda:L(0,12),lambda:L(-1,1),lambda:L(-3,3)); Z=P(lambda:L(-12,0),lambda:L(0,12),lambda:L(-1,1),lambda:L(-3,3))   # s/l, and P l or P s
    e=P(lambda:L(-14,0),lambda:L(-3,0),lambda:L(-2.2,-1)); w=lambda:e*P(U,lambda:L(-8,0),lambda:0.); q=lambda:math.sqrt(e)*P(U,lambda:L(-8,0),lambda:0.)*r.choice((-1,1))
    deep=U()<.12
    if deep: j=L(-3,-.6); l=1/j; Z=L(.8,6); sl=L(-3,0) if U()<.7 else L(0,3); e=L(-9,-2.1)      # more points in the corner l, P l -> infinity
    M=min(w(),.01*l); al,be,ga=q(),q(),abs(q())
    if U()<.3: al=-be*l*l*(1+L(-8,-1)*r.choice((-1,1)))                                  # B much larger than j al
    if deep: be=e*U()*r.choice((-1,1)); al=min(1.,be*l*l*U()*r.choice((-1,1)),key=abs); ga=math.sqrt(e)*L(-1.5,0)
    elif U()<.3: be*=e; al*=e; ga*=L(-8,0)                                                # B small
    if abs(al)>1: al=q()
    pt=dict(j=j,sl=sl,Z=Z,k=M*j); first=2*M+w()+w()+al*al+ga*ga+w()+w()+w()+q()**2+w()   # the part that is not in the second blow-up: |k|, Lambda, T, q22, g11, g12, p12, 1-d
    second=be*be+w()+w()+w()+q()**2+w()+w()                                              # q11, qb, g22, p21, 1-c, (s/l)(1-U)
    pt['S']=first+second; pt['R']=second; pt['B']=math.hypot((j*j*al-be)/2,j*j*ga); pt['r2']=9.
    if pt['S']>.01: pt['r2']=j*j+(1/Z if sl<=1 else sl/Z)+(1+be)**2+abs(1-sl)                # rough lower bound of rho^2 away from the end LB
    return pt
def point_lb(r):
    """near l -> infinity, s/l -> 1, a22/l -> -1, U, c -> 0"""
    L=lambda a,b:10**r.uniform(a,b); e=L(-10,0); w=lambda:e*r.choice((r.random(),L(-8,0),0.)); j=math.sqrt(max(w(),1e-30)); j=min(j,1.); z=max(w(),1e-30); sl=max(1+w()*r.choice((-1,1)),1e-6); rest=sum(w() for _ in range(7))
    return dict(j=j,sl=sl,Z=1/z if sl<=1 else sl/z,k=min(.8*r.random()*j,.01),S=1.,R=1.,B=.5,r2=j*j+z+abs(1-sl)+rest,lb=1)
def point_big(r):
    """l, P l -> infinity, a22/l -> 0, U, c -> 1 with Sigma of order one"""
    L=lambda a,b:10**r.uniform(a,b); S=L(-1.2,1.03); h2=L(-9,-1.4); w=lambda:h2*r.random(); j=math.sqrt(w()); iz=w(); R=S*w(); B=S*h2*L(-3,1.5); sl=r.choice((L(-2,0),L(0,2),1+L(-6,-1)*r.choice((-1,1)))); return dict(j=max(j,1e-8),sl=sl,Z=1/max(iz,1e-12),k=min(.01,.8*r.random()*j),S=S,R=min(R,S),B=B,r2=9.)
def inside(c,p):
    _,cmd,k0,k1,_m,ev=c; prog,sc,zc=cmd[0],cmd[2],cmd[3]; j,sl,Z,S=p['j'],p['sl'],p['Z'],p['S']; a,b=map(float,ev.get('JR','0:1').split(':')); eps=1e-9
    if 'LB' in ev: return p['r2']<=k1*k1*(1+1e-12) and a<=j/math.sqrt(p['r2'])<=b and p['k']<=float(ev['KMAX'])
    if (sl<=1)!=(sc=='1') or (Z<=1)!=(zc=='1'): return False
    if prog.endswith('scal'):
        if not(k0<=p['k']<=k1 and a<=j<=b): return False
        return ('CUT' not in ev or S>=float(ev['CUT'])**2*(1-1e-12)) and ('LBCUT' not in ev or p['r2']>=float(ev['LBCUT'])**2*(1-1e-12)) and ('HCUT' not in ev or j*j+1/Z+p['R']/S>=float(ev['HCUT'])**2*(1-1e-12) or sl<.25)
    ps=ev.get('PS'); iz=1/Z; H2='H2' in ev; t2=S+(sl if ps=='1' and not H2 else 0); T2=t2
    if H2:
        h2=j*j+iz+p['R']/S+(sl/S if ps=='1' else 0); h=math.sqrt(h2); T2=S*h2
        if h>float(ev['H0']) or not a<=j/h<=b: return False
    elif not a<=j<=b: return False
    if 'BIG' in ev and ps=='2' and sl<.25: return False
    if 'QH' in ev and (T2/max(p['B'],1e-300)>h if ev['QH']=='1' else T2/max(p['B'],1e-300)<h): return False      # q = T^2/B
    if ps=='1' and sl/T2>.5+eps: return False
    if ps=='2' and T2>sl: return False
    if 'CUT' in ev and j*j+iz+p['R']/t2<float(ev['CUT'])**2*(1-1e-12): return False
    if 'BM' in ev and ((ps is None and j<.5) or (p['B']<T2 if ev['BM']=='1' else p['B']>T2)): return False
    return k0<=math.sqrt(t2)<=k1
def uncovered(cells,n=30000,seed=1):
    r=random.Random(seed); bad=0; used=[0]*len(cells); ex=None
    for q in range(n):
        p=point_lb(r) if q%4==3 else point_big(r) if q%8==2 else point(r)
        if p['k']>.01 or p['S']<=0: continue
        hit=[i for i,c in enumerate(cells) if inside(c,p)]
        for i in hit: used[i]+=1
        if not hit: bad+=1; ex=p
    return bad,used,ex
